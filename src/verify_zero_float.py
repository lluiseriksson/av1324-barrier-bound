#!/usr/bin/env python3
"""
Pure-stdlib, zero-float exact rational/integer verifier (C00-C09) for:
  gr(Av(1324)) <= 13.061659  (k=4, 48,683 states)
  gr(Av(1324)) <= 13.065308  (k=3,  7,106 states, also Lean 4.36.0 kernel-verified)
"""
import ast
import itertools
import json
import math
import os
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, "data")


# ============================================================================
# C00: AST Zero-Float Self-Audit
# ============================================================================
def verify_c00_ast():
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    n_float_const = 0
    n_float_call = 0
    n_float_imp = 0
    forbidden_mods = {"numpy", "scipy", "mpmath", "sympy", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_float_const += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                n_float_call += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    n_float_imp += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                n_float_imp += 1
    assert (n_float_const, n_float_call, n_float_imp) == (0, 0, 0), (
        f"AST violation: {(n_float_const, n_float_call, n_float_imp)}"
    )
    return (n_float_const, n_float_call, n_float_imp)


# ============================================================================
# Helpers: Exact Sparse Multivariate Polynomial over Fraction (zero SymPy!)
# ============================================================================
class SPoly:
    """Sparse multivariate polynomial in N variables: dict[tuple[int,...], Fraction]."""
    __slots__ = ("n", "d")

    def __init__(self, n, d=None):
        self.n = n
        self.d = {} if d is None else {k: v for k, v in d.items() if v != 0}

    @staticmethod
    def const(n, c):
        c = F(c)
        return SPoly(n, {(0,) * n: c} if c != 0 else {})

    @staticmethod
    def var(n, i):
        t = [0] * n
        t[i] = 1
        return SPoly(n, {tuple(t): F(1)})

    def __add__(self, o):
        if not isinstance(o, SPoly):
            o = SPoly.const(self.n, o)
        r = dict(self.d)
        for k, v in o.d.items():
            nv = r.get(k, F(0)) + v
            if nv == 0:
                r.pop(k, None)
            else:
                r[k] = nv
        return SPoly(self.n, r)

    def __radd__(self, o):
        return self.__add__(o)

    def __neg__(self):
        return SPoly(self.n, {k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        if not isinstance(o, SPoly):
            o = SPoly.const(self.n, o)
        return self + (-o)

    def __rsub__(self, o):
        return SPoly.const(self.n, o) - self

    def __mul__(self, o):
        if not isinstance(o, SPoly):
            c = F(o)
            return SPoly(self.n, {} if c == 0 else {k: v * c for k, v in self.d.items()})
        r = {}
        n = self.n
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(k1[i] + k2[i] for i in range(n))
                nv = r.get(k, F(0)) + v1 * v2
                if nv == 0:
                    r.pop(k, None)
                else:
                    r[k] = nv
        return SPoly(n, r)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __pow__(self, e):
        res = SPoly.const(self.n, 1)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def diff(self, idx):
        r = {}
        for k, v in self.d.items():
            if k[idx] > 0:
                nk = list(k)
                nk[idx] -= 1
                r[tuple(nk)] = v * k[idx]
        return SPoly(self.n, r)

    def is_zero(self):
        return len(self.d) == 0

    def is_scalar_multiple_of(self, other):
        if self.is_zero() or other.is_zero():
            return self.is_zero() and other.is_zero()
        if len(self.d) != len(other.d):
            return False
        k0 = next(iter(self.d))
        if k0 not in other.d:
            return False
        ratio = self.d[k0] / other.d[k0]
        for k, v in self.d.items():
            if k not in other.d or v != ratio * other.d[k]:
                return False
        return True


def spoly_from_terms(n, terms):
    return SPoly(n, {tuple(m): F(c) for m, c in terms})


# ============================================================================
# Helpers: Exact Rational Interval Arithmetic (pure Fraction + fast int eval)
# ============================================================================
class Ival:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert lo <= hi
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        if not isinstance(o, Ival):
            o = Ival(o)
        return Ival(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        if not isinstance(o, Ival):
            o = Ival(o)
        return Ival(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self):
        return Ival(-self.hi, -self.lo)

    def __mul__(self, o):
        if not isinstance(o, Ival):
            return Ival(self.lo * o, self.hi * o) if o >= 0 else Ival(self.hi * o, self.lo * o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Ival(min(p), max(p))

    def __rmul__(self, o):
        return self.__mul__(o)

    def abs_max(self):
        return max(abs(self.lo), abs(self.hi))


def diff_terms(terms, idx):
    out = []
    for m, c in terms:
        if m[idx] > 0:
            nm = list(m)
            nm[idx] -= 1
            out.append((nm, c * m[idx]))
    return out


def p1_mul_int(a, b):
    la, lb = len(a), len(b)
    r = [0] * (la + lb - 1)
    for i in range(la):
        ai = a[i]
        if ai:
            for j in range(lb):
                bj = b[j]
                if bj:
                    r[i + j] += ai * bj
    return r


def eval_along_line_ival(terms, u0, s, hz):
    nvar = len(u0)
    max_p = [0] * nvar
    for m, _ in terms:
        for i, e in enumerate(m):
            if e > max_p[i]:
                max_p[i] = e
    D = [math.lcm(u0[i].denominator, s[i].denominator) for i in range(nvar)]
    pows = []
    Dpows = []
    for i in range(nvar):
        a0 = u0[i].numerator * (D[i] // u0[i].denominator)
        a1 = s[i].numerator * (D[i] // s[i].denominator)
        lin = [a0, a1] if a1 != 0 else [a0]
        pv = [[1]]
        dp = [1]
        for e in range(1, max_p[i] + 1):
            pv.append(p1_mul_int(pv[-1], lin))
            dp.append(dp[-1] * D[i])
        pows.append(pv)
        Dpows.append(dp)
    D_tot = 1
    for i in range(nvar):
        D_tot *= Dpows[i][max_p[i]]
    coeffs = []
    for m, c in terms:
        sc = c
        for i, e in enumerate(m):
            rem = max_p[i] - e
            if rem:
                sc *= Dpows[i][rem]
        p = [sc]
        for i, e in enumerate(m):
            if e:
                p = p1_mul_int(p, pows[i][e])
        if len(p) > len(coeffs):
            coeffs.extend([0] * (len(p) - len(coeffs)))
        for k, ck in enumerate(p):
            coeffs[k] += ck
    if not coeffs:
        return Ival(F(0))
    deg = len(coeffs) - 1
    hn, hd = hz.numerator, hz.denominator
    hd_pows = [1]
    for _ in range(deg):
        hd_pows.append(hd_pows[-1] * hd)
    lo_int = coeffs[0] * hd_pows[deg]
    hi_int = lo_int
    hn_p = 1
    for k in range(1, deg + 1):
        hn_p *= hn
        ck = coeffs[k]
        if ck == 0:
            continue
        term = ck * hn_p * hd_pows[deg - k]
        if k % 2 == 0:
            if term > 0:
                hi_int += term
            else:
                lo_int += term
        else:
            ab = abs(term)
            lo_int -= ab
            hi_int += ab
    den = D_tot * hd_pows[deg]
    return Ival(F(lo_int, den), F(hi_int, den))


def eval_poly_ival(terms, vals):
    nvar = len(vals)
    max_p = [0] * nvar
    for m, _ in terms:
        for i, e in enumerate(m):
            if e > max_p[i]:
                max_p[i] = e
    D = [math.lcm(vals[i].lo.denominator, vals[i].hi.denominator) for i in range(nvar)]
    pows = []
    Dpows = []
    for i in range(nvar):
        lo0 = vals[i].lo.numerator * (D[i] // vals[i].lo.denominator)
        hi0 = vals[i].hi.numerator * (D[i] // vals[i].hi.denominator)
        pv = [(1, 1)]
        dp = [1]
        for e in range(1, max_p[i] + 1):
            dp.append(dp[-1] * D[i])
            if e == 1:
                pv.append((lo0, hi0))
            elif e % 2 == 1:
                pv.append((lo0**e, hi0**e))
            elif lo0 >= 0:
                pv.append((lo0**e, hi0**e))
            elif hi0 <= 0:
                pv.append((hi0**e, lo0**e))
            else:
                pv.append((0, max(lo0**e, hi0**e)))
        pows.append(pv)
        Dpows.append(dp)
    D_tot = 1
    for i in range(nvar):
        D_tot *= Dpows[i][max_p[i]]
    acc_lo = 0
    acc_hi = 0
    for m, c in terms:
        sc = c
        for i, e in enumerate(m):
            rem = max_p[i] - e
            if rem:
                sc *= Dpows[i][rem]
        tlo, thi = sc, sc
        for i, e in enumerate(m):
            if e:
                a, b = pows[i][e]
                p1, p2, p3, p4 = tlo * a, tlo * b, thi * a, thi * b
                tlo = min(p1, p2, p3, p4)
                thi = max(p1, p2, p3, p4)
        acc_lo += tlo
        acc_hi += thi
    return Ival(F(acc_lo, D_tot), F(acc_hi, D_tot))


def eval_poly_rat(terms, vals):
    acc = F(0)
    for m, c in terms:
        t = F(c)
        for i, e in enumerate(m):
            if e:
                t *= vals[i] ** e
        acc += t
    return acc


# ============================================================================
# C01: Brute-Force Verification of Theorem 1(a) & 1(b) on Av_n(1324), n=4..7
# ============================================================================
def av1324(p):
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[j] <= p[i]:
                continue
            for k in range(j + 1, n):
                if p[i] < p[k] < p[j]:
                    for l in range(k + 1, n):
                        if p[l] > p[j]:
                            return False
    return True


def av213(pts):
    m = len(pts)
    for i in range(m):
        for j in range(i + 1, m):
            if pts[j][1] < pts[i][1]:
                for k in range(j + 1, m):
                    if pts[k][1] > pts[i][1]:
                        return False
    return True


def av132(pts):
    m = len(pts)
    for i in range(m):
        for j in range(i + 1, m):
            if pts[j][1] > pts[i][1]:
                for k in range(j + 1, m):
                    if pts[i][1] < pts[k][1] < pts[j][1]:
                        return False
    return True


def greedy_staircase_coloring(p):
    """Exact greedy descending (Av(213), Av(132)) staircase coloring of pi in Av(1324)."""
    n = len(p)
    rem = [(i, p[i]) for i in range(n)]
    blue, red = [], []
    is_blue = True
    while rem:
        if is_blue:
            rem_y = sorted(rem, key=lambda t: -t[1])
            chosen = []
            for pt in rem_y:
                cand = sorted(chosen + [pt], key=lambda t: t[0])
                if av213(cand):
                    chosen.append(pt)
                else:
                    break
            ymin = min(t[1] for t in chosen)
            blue.extend(chosen)
            rem = [t for t in rem if t[1] < ymin]
        else:
            rem_x = sorted(rem, key=lambda t: t[0])
            chosen = []
            for pt in rem_x:
                cand = chosen + [pt]
                if av132(cand):
                    chosen.append(pt)
                else:
                    break
            xmax = max(t[0] for t in chosen)
            red.extend(chosen)
            rem = [t for t in rem if t[0] > xmax]
        is_blue = not is_blue
    blue.sort(key=lambda t: t[0])
    red.sort(key=lambda t: t[0])
    return blue, red


def verify_c01_theorems_1ab():
    checked = 0
    for n in range(4, 8):
        for p in itertools.permutations(range(n)):
            if not av1324(p):
                continue
            checked += 1
            blue, red = greedy_staircase_coloring(p)
            assert av213(blue) and av132(red)
            for bx, by in blue:
                for rx, ry in red:
                    assert not (ry > by and rx > bx)
            rlm = []
            mx = -1
            for x, y in reversed(blue):
                if y > mx:
                    mx = y
                    rlm.append((x, y))
            lrm = []
            mn = n + 1
            for x, y in red:
                if y < mn:
                    mn = y
                    lrm.append((x, y))
            mB = {(x, y): sum(1 for rx, ry in rlm if rx > x and ry > y) for x, y in blue}
            mR = {(x, y): sum(1 for lx, ly in lrm if lx < x and ly < y) for x, y in red}
            for bx, by in blue:
                pv = mB[(bx, by)]
                if pv == 0:
                    continue
                for rx, ry in red:
                    qv = mR[(rx, ry)]
                    if qv == 0 or by >= ry:
                        continue
                    nb0 = sum(1 for ex, ey in rlm if by < ey < ry)
                    nr0 = sum(1 for fx, fy in lrm if by < fy < ry)
                    assert nb0 >= pv or nr0 >= qv
            blue_by_y = sorted(blue, key=lambda t: t[1])
            for i in range(len(blue_by_y) - 1):
                d1, d2 = mB[blue_by_y[i]], mB[blue_by_y[i + 1]]
                if d1 > 0 and d2 > 0:
                    assert d1 >= d2
            red_by_y = sorted(red, key=lambda t: t[1])
            for i in range(len(red_by_y) - 1):
                d1, d2 = mR[red_by_y[i]], mR[red_by_y[i + 1]]
                if d1 > 0 and d2 > 0:
                    assert d1 <= d2
    assert checked == 3401
    return checked


# ============================================================================
# C02: Brute-Force Domino GF Verification in Exact Fraction (n=0..6)
# ============================================================================
def word_weight_2p(word, x, s1):
    w = F(1)
    i = 0
    m = len(word)
    while i < m:
        if word[i] == 0:
            i += 1
        else:
            j = i
            while j < m and word[j] > 0:
                j += 1
            run = word[i:j]
            w *= x ** len(run)
            if len(run) == 1 and run[0] == 1:
                w *= s1
            else:
                w *= x
            i = j
    return w


def exact_domino_series(x, s1, N):
    def padd(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(n)]
    def psub(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else F(0)) - (b[i] if i < len(b) else F(0)) for i in range(n)]
    def pmul(a, b):
        if not a or not b:
            return []
        r = [F(0)] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        r[i + j] += ai * bj
        while r and r[-1] == 0:
            r.pop()
        return r
    def pscale(a, c):
        return [ai * c for ai in a] if c else []
    def sadd(A, B):
        return [padd(A[k], B[k]) for k in range(N + 1)]
    def sadd_all(lst):
        R = [[] for _ in range(N + 1)]
        for X in lst:
            R = sadd(R, X)
        return R
    def ssub(A, B):
        return [psub(A[k], B[k]) for k in range(N + 1)]
    def sscale(A, c):
        return [pscale(A[k], c) for k in range(N + 1)]
    def sshift_z(A, m):
        return [[] for _ in range(m)] + [A[k] for k in range(N + 1 - m)]
    def sshift_v(A):
        return [([F(0)] + A[k]) if A[k] else [] for k in range(N + 1)]
    def sdiv_v(A):
        return [A[k][1:] if len(A[k]) > 1 else [] for k in range(N + 1)]
    def sat_v0(A):
        return [[A[k][0]] if A[k] and A[k][0] else [] for k in range(N + 1)]
    def smul(A, B):
        R = [[] for _ in range(N + 1)]
        for i in range(N + 1):
            if not A[i]:
                continue
            for j in range(N + 1 - i):
                if B[j]:
                    R[i + j] = padd(R[i + j], pmul(A[i], B[j]))
        return R
    def sinv(A):
        inv0 = F(1) / A[0][0]
        R = [[] for _ in range(N + 1)]
        R[0] = [inv0]
        for k in range(1, N + 1):
            s = []
            for i in range(1, k + 1):
                if A[i] and R[k - i]:
                    s = padd(s, pmul(A[i], R[k - i]))
            R[k] = pscale(s, -inv0)
        return R

    d = s1 - x
    ONE = [[F(1)]] + [[] for _ in range(N)]
    U = [[F(1)]] + [[] for _ in range(N)]
    for _ in range(N + 1):
        inv_U = sinv(ssub(ONE, sscale(sshift_z(U, 1), x)))
        U = sadd_all([
            ONE, sshift_z(U, 1),
            sscale(sshift_z(smul(smul(U, U), inv_U), 2), x * x),
            sscale(sshift_z(U, 2), d * x),
        ])
    denomL = ssub(ONE, sadd(sscale(sshift_z(ONE, 1), x), sshift_v(sshift_z(ONE, 1))))
    inv_denomL = sinv(denomL)
    one_mxz = ssub(ONE, sscale(sshift_z(ONE, 1), x))
    inv_1mxz = sinv(one_mxz)
    LA = [[] for _ in range(N + 1)]
    for _ in range(N + 1):
        LB1 = smul(sshift_z(one_mxz, 1), smul(inv_denomL, sadd(ONE, LA)))
        LB2 = smul(sscale(sshift_z(ONE, 1), x), smul(inv_1mxz, LB1))
        LA_m0 = ssub(LA, sat_v0(LA))
        LA = sadd_all([
            LB1, sscale(sshift_z(LB1, 1), x * s1), sscale(sshift_z(LB2, 1), x * x),
            sscale(sshift_z(sdiv_v(LA_m0), 1), x * x), sscale(sshift_z(LA_m0, 1), x),
        ])
    LB1 = smul(sshift_z(one_mxz, 1), smul(inv_denomL, sadd(ONE, LA)))
    LB2 = smul(sscale(sshift_z(ONE, 1), x), smul(inv_1mxz, LB1))
    A = [[F(1)]] + [[] for _ in range(N)]
    B1 = [[] for _ in range(N + 1)]
    B2 = [[] for _ in range(N + 1)]
    inv_U = sinv(ssub(ONE, sscale(sshift_z(U, 1), x)))
    for _ in range(N + 2):
        T = sadd(A, sshift_v(sadd(B1, B2)))
        inv_TU = smul(sinv(ssub(ONE, sscale(sshift_z(T, 1), x))), inv_U)
        Phi0 = sscale(sshift_z(ssub(inv_TU, ONE), 1), x)
        Phi = sadd(Phi0, sscale(sshift_z(ONE, 2), d * x))
        kappa = ssub(ssub(ONE, sshift_z(ONE, 1)), Phi)
        B1_n = smul(sadd(sshift_z(T, 1), sscale(sshift_z(smul(T, LB1), 2), d * x)), sinv(kappa))
        B2_n = smul(
            sadd(sscale(sshift_z(B1_n, 1), x), sscale(sshift_z(smul(T, LB2), 2), d * x)),
            sinv(ssub(kappa, sscale(sshift_z(ONE, 1), x))),
        )
        A_m0 = ssub(A, sat_v0(A))
        term_U = ssub(ssub(inv_U, ONE), sscale(sshift_z(U, 1), x))
        A_n = sadd_all([
            ONE, sshift_z(T, 1), smul(sadd(sshift_z(ONE, 1), Phi), A),
            sscale(sshift_z(B1_n, 1), x * s1), sscale(sshift_z(B2_n, 1), x * x),
            sscale(sshift_z(A_m0, 1), x), sscale(sshift_z(sdiv_v(A_m0), 1), x * x),
            term_U, sscale(sshift_z(smul(T, LA), 2), d * x),
            sscale(smul(U, Phi0), F(-1)),
        ])
        A, B1, B2 = A_n, B1_n, B2_n
    T = sadd(A, sshift_v(sadd(B1, B2)))
    d_seq = [A[k][0] if A[k] else F(0) for k in range(N + 1)]
    u_seq = [U[k][0] if U[k] else F(0) for k in range(N + 1)]
    return d_seq, u_seq, T


def verify_c02_domino_brute():
    dom_words = {n: [] for n in range(1, 7)}
    for n in range(1, 7):
        for p in itertools.permutations(range(n)):
            if not av1324(p):
                continue
            for k in range(n + 1):
                l_pts = [(x, y) for x, y in enumerate(p) if y < k]
                u_pts = [(x, y) for x, y in enumerate(p) if y >= k]
                if not (av132(l_pts) and av213(u_pts)):
                    continue
                rlm = []
                mx = -1
                for x, y in reversed(u_pts):
                    if y > mx:
                        mx = y
                        rlm.append((x, y))
                wu = tuple(
                    0 if (c := sum(1 for rx, ry in rlm if rx > x and ry > y)) == 0 else (1 if c == 1 else 2)
                    for x, y in sorted(u_pts, key=lambda t: t[1])
                )
                lrm = []
                mn = n + 1
                for x, y in l_pts:
                    if y < mn:
                        mn = y
                        lrm.append((x, y))
                wl = tuple(
                    0 if (c := sum(1 for lx, ly in lrm if lx < x and ly < y)) == 0 else (1 if c == 1 else 2)
                    for x, y in sorted(l_pts, key=lambda t: t[1])
                )
                dom_words[n].append((wu, wl))

    for xp, xq, sp_n, sp_d, fn in [
        (3, 4, 21, 25, "krawczyk_34_2125.json"),
        (149, 200, 837, 1000, "krawczyk_149200_8371000.json"),
    ]:
        xv, s1v = F(xp, xq), F(sp_n, sp_d)
        d_seq, u_seq, T_ser = exact_domino_series(xv, s1v, 6)
        for n in range(1, 7):
            brute = sum(
                (word_weight_2p(wu, xv, s1v) * word_weight_2p(wl, xv, s1v) for wu, wl in dom_words[n]),
                F(0),
            )
            assert brute == d_seq[n], f"Mismatch at n={n}: {brute} != {d_seq[n]}"
        with open(os.path.join(DATA, fn), "r") as fh:
            cert = json.load(fh)
        w0 = [F(a, b) for a, b in cert["w0"]]
        assert u_seq[2] == F(*cert["u2"]) and d_seq[2] == F(*cert["d2"])
        t2_comb = T_ser[2][0] + T_ser[1][1] * (xv * xv)
        assert t2_comb == w0[1] and d_seq[3] == w0[2] and u_seq[3] == w0[3]
    return sum(len(dom_words[n]) for n in range(1, 7))


# ============================================================================
# C03: Exact Sparse-Polynomial Identity Verification of g_terms
# ============================================================================
def verify_c03_poly_identities():
    for fn in ["krawczyk_34_2125.json", "krawczyk_149200_8371000.json"]:
        with open(os.path.join(DATA, fn), "r") as fh:
            cert = json.load(fh)
        x = F(*cert["x"])
        s1 = F(*cert["s1"])
        d = s1 - x
        u2 = F(*cert["u2"])
        d2 = F(*cert["d2"])
        assert u2 == 1 + x * s1 and d2 == 4 + 2 * x * s1

        z, vb, Tb, Db, Ub = (SPoly.var(5, i) for i in range(5))
        v = (x * x) * z + (z ** 2) * vb
        T = 1 + 2 * z + (z ** 2) * Tb
        D = 1 + 2 * z + d2 * (z ** 2) + (z ** 3) * Db
        U = 1 + z + u2 * (z ** 2) + (z ** 3) * Ub

        eqU = (1 - x * z * U) * (U - 1 - z * U - (d * x) * (z ** 2) * U) - (x * x) * (z ** 2) * (U ** 2)
        gU_cert = spoly_from_terms(5, cert["g_terms"][0])
        assert eqU.is_scalar_multiple_of((z ** 3) * gU_cert), f"eqU mismatch in {fn}"

        D1 = 1 - x * z * U
        D2 = 1 - x * z * T
        D3 = 1 - x * z - v * z
        poly_L = (1 - x * z) * (1 + (x * s1) * z) + (x ** 3) * (z ** 2)
        D_LA = v * D3 * (1 - x * z) - (x * x) * z * D3 - v * z * poly_L
        N_LA = v * z * poly_L - x * z * (v + x) * D3 * (U - 1)
        sum_L_div_D3 = v * (1 - x * z) - (x * x) * z - x * z * (v + x) * (U - 1)
        assert (D_LA + N_LA - D3 * sum_L_div_D3).is_zero()
        N_LB1 = z * (1 - x * z) * sum_L_div_D3
        N_LB2 = x * (z ** 2) * sum_L_div_D3

        D12 = D1 * D2
        N_Phi0 = x * z * (1 - D12)
        N_Phi = N_Phi0 + (d * x) * (z ** 2) * D12
        N_kap = (1 - z) * D12 - N_Phi
        N_kap2 = N_kap - x * z * D12
        N_B1 = z * T * D12 * (D_LA + (d * x) * z * N_LB1)
        N_B2 = D12 * (x * z * N_B1 + (d * x) * (z ** 2) * T * N_LB2 * N_kap)
        DEN_B = D_LA * N_kap * N_kap2
        N_A = T * DEN_B - v * (N_B1 * N_kap2 + N_B2)

        EQ_NUM = (
            v * N_kap * N_A
            - v * D12 * (1 + z * T) * DEN_B
            - v * D12 * ((x * s1) * z * N_B1 * N_kap2 + (x * x) * z * N_B2)
            - x * z * (v + x) * D12 * (N_A - D * DEN_B)
            - v * DEN_B * (D2 * (1 - D1 - x * z * U * D1) - U * N_Phi0)
            - v * D12 * (d * x) * (z ** 2) * T * N_LA * N_kap * N_kap2
        )

        gP_cert = spoly_from_terms(5, cert["g_terms"][1])
        gPT_cert = spoly_from_terms(5, cert["g_terms"][2])
        gPv_cert = spoly_from_terms(5, cert["g_terms"][3])
        assert gP_cert.diff(2).is_scalar_multiple_of(gPT_cert), f"gPT != dgP/dTb in {fn}"
        assert gP_cert.diff(1).is_scalar_multiple_of(gPv_cert), f"gPv != dgP/dvb in {fn}"

        def split_lin(P_sp, idx):
            p0, p1 = {}, {}
            for k, val in P_sp.d.items():
                e = k[idx]
                assert e in (0, 1)
                nk = k[:idx] + (0,) + k[idx + 1:]
                if e == 0:
                    p0[nk] = val
                else:
                    p1[nk] = val
            return SPoly(5, p0), SPoly(5, p1)

        A0, A1 = split_lin(gP_cert, 3)
        E0, E1 = split_lin(EQ_NUM, 3)
        assert not A1.is_zero() and not E1.is_zero()
        assert (E0 * A1 - E1 * A0).is_zero(), f"E0*A1 - E1*A0 != 0 in {fn}"

        w0 = [F(a, b) for a, b in cert["w0"]]
        g0 = [eval_poly_rat(cert["g_terms"][i], [F(0)] + w0) for i in range(4)]
        assert all(val == 0 for val in g0), f"w0 not exact root at z=0 in {fn}"
    return 2


# ============================================================================
# C04 & C05: Exact-Q Linear-Predictor Krawczyk Continuation Verification
# ============================================================================
def verify_krawczyk_json(fn):
    with open(os.path.join(DATA, fn), "r") as fh:
        cert = json.load(fh)
    g_terms = cert["g_terms"]
    J_terms = [[diff_terms(g_terms[i], j + 1) for j in range(4)] for i in range(4)]
    dJw_terms = [[[diff_terms(J_terms[i][j], k + 1) for k in range(4)] for j in range(4)] for i in range(4)]

    w0 = [F(a, b) for a, b in cert["w0"]]
    z_cert = F(*cert["z_cert"])
    steps = cert["steps"]
    junctions = cert["junctions"]
    assert len(junctions) == len(steps) - 1

    def check_step_dict(sd):
        za = F(*sd["za"])
        zb = F(*sd["zb"])
        z_mid = (za + zb) / 2
        hz = (zb - za) / 2
        w_mid = [F(a, b) for a, b in sd["w_mid"]]
        slope = [F(a, b) for a, b in sd["slope"]]
        rad = [F(a, b) for a, b in sd["rad"]]
        Y = [[F(a, b) for a, b in row] for row in sd["Y"]]
        assert all(r > 0 for r in rad)

        u0 = [z_mid] + w_mid
        u_slope = [F(1)] + slope
        f_iv = [eval_along_line_ival(g_terms[i], u0, u_slope, hz) for i in range(4)]
        Yf = []
        for i in range(4):
            s = Ival(F(0))
            for j in range(4):
                s = s + Y[i][j] * f_iv[j]
            Yf.append(s)
        Iz = Ival(za, zb)
        w_env = [Ival(w_mid[k] - abs(slope[k]) * hz - rad[k], w_mid[k] + abs(slope[k]) * hz + rad[k]) for k in range(4)]
        u_env = [Iz] + w_env
        J_iv = []
        for i in range(4):
            row = []
            for j in range(4):
                j_line = eval_along_line_ival(J_terms[i][j], u0, u_slope, hz)
                for k in range(4):
                    if dJw_terms[i][j][k]:
                        j_line = j_line + eval_poly_ival(dJw_terms[i][j][k], u_env) * Ival(-rad[k], rad[k])
                row.append(j_line)
            J_iv.append(row)
        M_iv = []
        for i in range(4):
            row = []
            for j in range(4):
                s = Ival(F(1) if i == j else F(0))
                for k in range(4):
                    s = s - Y[i][k] * J_iv[k][j]
                row.append(s)
            M_iv.append(row)
        norm_inf = max(sum(M_iv[i][j].abs_max() for j in range(4)) for i in range(4))
        assert norm_inf < F(1), f"Non-contractive Krawczyk step: norm={norm_inf}"
        for i in range(4):
            rad_term = Ival(F(0))
            for j in range(4):
                rad_term = rad_term + M_iv[i][j] * Ival(-rad[j], rad[j])
            K_i = (-Yf[i]) + rad_term
            assert K_i.lo > -rad[i] and K_i.hi < rad[i], f"Krawczyk inclusion failed on coord {i}"
        return za, zb, w_mid, slope, rad, norm_inf

    parsed = []
    max_norm = F(0)
    for idx, sd in enumerate(steps):
        za, zb, w_mid, slope, rad, nrm = check_step_dict(sd)
        if nrm > max_norm:
            max_norm = nrm
        hz = (zb - za) / 2
        if idx == 0:
            assert za == F(0)
            for i in range(4):
                assert abs(w0[i] - (w_mid[i] - slope[i] * hz)) < rad[i]
        else:
            pza, pzb, pw, ps, pr, _ = parsed[-1]
            assert za == pzb, f"Gap between step {idx-1} and {idx}"
            phz = (pzb - pza) / 2
            prev_c = [pw[i] + ps[i] * phz for i in range(4)]
            cur_c = [w_mid[i] - slope[i] * hz for i in range(4)]
            inter_lo = [max(prev_c[i] - pr[i], cur_c[i] - rad[i]) for i in range(4)]
            inter_hi = [min(prev_c[i] + pr[i], cur_c[i] + rad[i]) for i in range(4)]
            jza, jzb, jw, js, jr, _ = check_step_dict(junctions[idx - 1])
            assert jza == za and jzb == za
            for i in range(4):
                assert jw[i] - jr[i] >= inter_lo[i] and jw[i] + jr[i] <= inter_hi[i]
        parsed.append((za, zb, w_mid, slope, rad, nrm))
    assert parsed[-1][1] == z_cert
    return len(steps), len(junctions), max_norm, z_cert


# ============================================================================
# C06 & C07: Exact-Z Minimized Lookahead Shuffle Automaton Verification
# ============================================================================
def build_min_automaton(k):
    B_words, R_words = [], []
    def gen(depth, val, last, isB):
        if depth == k:
            (B_words if isB else R_words).append(val)
            return
        for c in range(3):
            if isB and last == 1 and c == 2:
                continue
            if (not isB) and last == 2 and c == 1:
                continue
            gen(depth + 1, val * 3 + c, c, isB)
    gen(0, 0, -1, True)
    gen(0, 0, -1, False)
    nB, nR = len(B_words), len(R_words)
    p3 = 3 ** (k - 1)
    p3_2 = p3 // 3
    B_idx = {w: i for i, w in enumerate(B_words)}
    R_idx = {w: i for i, w in enumerate(R_words)}
    B_u1 = [w // p3 for w in B_words]
    B_u2 = [(w // p3_2) % 3 for w in B_words]
    R_l1 = [w // p3 for w in R_words]
    R_l2 = [(w // p3_2) % 3 for w in R_words]
    B_shift, R_shift = [], []
    for w in B_words:
        tail, last = w % p3, w % 3
        sh = [B_idx[tail * 3 + c] for c in range(3) if not (last == 1 and c == 2)]
        while len(sh) < 3:
            sh.append(sh[-1])
        B_shift.append(sh)
    for w in R_words:
        tail, last = w % p3, w % 3
        sh = [R_idx[tail * 3 + c] for c in range(3) if not (last == 2 and c == 1)]
        while len(sh) < 3:
            sh.append(sh[-1])
        R_shift.append(sh)

    key_to_id = {}
    states = []
    def get_id(c0, c1, bi, ri, ui, li):
        if B_u1[ui] == 0:
            bi = 0
        if R_l1[li] == 0:
            ri = 0
        key = (c0, c1, bi, ri, ui, li)
        sid = key_to_id.get(key)
        if sid is None:
            sid = len(states)
            key_to_id[key] = sid
            states.append(key)
        return sid

    for ui in range(nB):
        for li in range(nR):
            get_id(0, 0, 0, 0, ui, li)
    head = 0
    while head < len(states):
        c0, c1, bi, ri, ui, li = states[head]
        head += 1
        u1, l1 = B_u1[ui], R_l1[li]
        nc0 = (c0 - 1 if c0 > 0 else 0) if u1 == 0 else (max(c0, 1) if u1 == 1 else 2)
        nc1 = (c1 - 1 if c1 > 0 else 0) if u1 == 0 else c1
        nbi = 1 if u1 > 0 else 0
        for nui in B_shift[ui]:
            get_id(nc0, nc1, nbi, ri, nui, li)
        if l1 == 0 or (l1 == 1 and c0 == 0) or (l1 == 2 and c0 == 0 and c1 == 0):
            rc0 = 0
            rc1 = c0 if l1 == 0 else (c1 if l1 == 1 else 0)
            nri = 1 if l1 > 0 else 0
            for nli in R_shift[li]:
                get_id(rc0, rc1, bi, nri, ui, nli)

    trans = []
    for c0, c1, bi, ri, ui, li in states:
        u1, u2, l1, l2 = B_u1[ui], B_u2[ui], R_l1[li], R_l2[li]
        nc0 = (c0 - 1 if c0 > 0 else 0) if u1 == 0 else (max(c0, 1) if u1 == 1 else 2)
        nc1 = (c1 - 1 if c1 > 0 else 0) if u1 == 0 else c1
        nbi = 1 if u1 > 0 else 0
        b_wt = 0 if u1 == 0 else (1 if bi == 1 else (3 if (u1 == 1 and u2 == 0) else 2))
        b_nxt = [
            key_to_id[(nc0, nc1, 0 if B_u1[nui] == 0 else nbi, 0 if R_l1[li] == 0 else ri, nui, li)]
            for nui in B_shift[ui]
        ]
        r_ok = l1 == 0 or (l1 == 1 and c0 == 0) or (l1 == 2 and c0 == 0 and c1 == 0)
        if r_ok:
            rc0 = 0
            rc1 = c0 if l1 == 0 else (c1 if l1 == 1 else 0)
            nri = 1 if l1 > 0 else 0
            r_wt = 0 if l1 == 0 else (1 if ri == 1 else (3 if (l1 == 1 and l2 == 0) else 2))
            r_nxt = [
                key_to_id[(rc0, rc1, 0 if B_u1[ui] == 0 else bi, 0 if R_l1[nli] == 0 else nri, ui, nli)]
                for nli in R_shift[li]
            ]
        else:
            r_wt = 0
            r_nxt = None
        trans.append((b_wt, b_nxt, r_ok, r_wt, r_nxt))
    return trans


def verify_bellman_int(k, xp, xq, sp_n, sp_d, fn):
    trans = build_min_automaton(k)
    with open(os.path.join(DATA, fn), "r") as fh:
        K = [int(line.strip()) for line in fh if line.strip()]
    assert len(K) == len(trans), f"State count mismatch: {len(K)} vs {len(trans)}"
    assert min(K) > 0
    L = math.lcm(xp * xp, xp * sp_n)
    w = [L, (L // xp) * xq, (L // (xp * xp)) * (xq * xq), (L // (xp * sp_n)) * (xq * sp_d)]
    lam_int = (L // xp) * (xp + xq)
    tight = 0
    for i, (b_wt, b_nxt, r_ok, r_wt, r_nxt) in enumerate(trans):
        lhs = w[b_wt] * max(K[b_nxt[0]], K[b_nxt[1]], K[b_nxt[2]])
        if r_ok:
            lhs += w[r_wt] * max(K[r_nxt[0]], K[r_nxt[1]], K[r_nxt[2]])
        rhs = lam_int * K[i]
        assert lhs <= rhs, f"Bellman failure at state {i}: {lhs} > {rhs}"
        if lhs == rhs:
            tight += 1
    return len(K), min(K), max(K), tight, F(xp + xq, xp)


# ============================================================================
# C08: Exact Characteristic Polynomial of ((01)^inf, (01)^inf)
# ============================================================================
def verify_c08_barrier_charpoly():
    W, lam = SPoly.var(2, 0), SPoly.var(2, 1)
    A = [[SPoly.const(2, 0) for _ in range(8)] for _ in range(8)]
    for c0 in range(2):
        for i in range(2):
            for j in range(2):
                r = 4 * c0 + 2 * i + j
                A[r][r] = A[r][r] + lam
                wB = SPoly.const(2, 1) if i == 0 else W
                nc0 = 0 if i == 0 else 1
                A[r][4 * nc0 + 2 * (1 - i) + j] = A[r][4 * nc0 + 2 * (1 - i) + j] - wB
                if j == 0 or c0 == 0:
                    wR = SPoly.const(2, 1) if j == 0 else W
                    A[r][2 * i + (1 - j)] = A[r][2 * i + (1 - j)] - wR
    memo = {}
    def det_rec(row, col_mask):
        if row == 8:
            return SPoly.const(2, 1)
        key = (row, col_mask)
        if key in memo:
            return memo[key]
        acc = SPoly.const(2, 0)
        sign = 1
        for c in range(8):
            if not (col_mask & (1 << c)):
                val = A[row][c]
                if not val.is_zero():
                    sub = det_rec(row + 1, col_mask | (1 << c))
                    acc = acc + val * sub if sign == 1 else acc - val * sub
                sign = -sign
        memo[key] = acc
        return acc
    cp = det_rec(0, 0)
    expected = (lam ** 4) * ((lam ** 4) - 4 * W * (lam ** 2) + 2 * (W ** 2))
    assert (cp - expected).is_zero(), "Charpoly mismatch!"
    lhs34 = F(21, 25) * F(49, 12) - 2
    assert lhs34 > 0 and lhs34 * lhs34 > 2
    lhs149 = F(837, 1000) * F(349 * 349, 200 * 149) - 2
    assert lhs149 > 0 and lhs149 * lhs149 > 2
    return True


# ============================================================================
# C09: Final Exact Rational Product Bounds
# ============================================================================
def verify_c09_final_bounds(lam3, z3, lam4, z4):
    b3 = lam3 / z3
    b4 = lam4 / z4
    assert b3 == F(700000, 53577) and b3 < F(13065308, 1000000)
    assert b4 == F(13960000, 1068777) and b4 < F(13061659, 1000000)
    return b3, b4


def main():
    c00 = verify_c00_ast()
    print(f"[C00] PASS  AST zero-float self-audit = {c00}", flush=True)
    c01 = verify_c01_theorems_1ab()
    print(f"[C01] PASS  Theorems 1(a) & 1(b) verified on all {c01} perms of Av_4..7(1324)", flush=True)
    c02 = verify_c02_domino_brute()
    print(f"[C02] PASS  Exact 2-param domino GF matched all {c02} dominoes (n=1..6, diff=0)", flush=True)
    c03 = verify_c03_poly_identities()
    print(f"[C03] PASS  Exact sparse-polynomial identities verified for {c03} BM-J systems", flush=True)
    s3, j3, n3, z3 = verify_krawczyk_json("krawczyk_34_2125.json")
    print(f"[C04] PASS  Krawczyk [0, {z3}] verified ({s3} steps, {j3} junctions, max_norm < 1)", flush=True)
    s4, j4, n4, z4 = verify_krawczyk_json("krawczyk_149200_8371000.json")
    print(f"[C05] PASS  Krawczyk [0, {z4}] verified ({s4} steps, {j4} junctions, max_norm < 1)", flush=True)
    ns3, kmin3, kmax3, t3, lam3 = verify_bellman_int(3, 3, 4, 21, 25, "weights_k3_34_2125.txt")
    print(f"[C06] PASS  k=3 Bellman ({ns3} states, lam={lam3}, K in [{kmin3},{kmax3}], tight={t3})", flush=True)
    ns4, kmin4, kmax4, t4, lam4 = verify_bellman_int(4, 149, 200, 837, 1000, "weights_k4_149200_8371000.txt")
    print(f"[C07] PASS  k=4 Bellman ({ns4} states, lam={lam4}, K in [{kmin4},{kmax4}], tight={t4})", flush=True)
    verify_c08_barrier_charpoly()
    print(f"[C08] PASS  Exact 8x8 barrier charpoly lam^4*(lam^4 - 4*W*lam^2 + 2*W^2) verified", flush=True)
    b3, b4 = verify_c09_final_bounds(lam3, z3, lam4, z4)
    print(f"[C09] PASS  FINAL CERTIFIED BOUNDS:", flush=True)
    print(f"            k=3: gr(Av(1324)) <= {b3} < 13.065308", flush=True)
    print(f"            k=4: gr(Av(1324)) <= {b4} < 13.061659", flush=True)
    print("ALL 10/10 ZERO-FLOAT CERTIFICATES (C00-C09) PASSED!", flush=True)


if __name__ == "__main__":
    main()
