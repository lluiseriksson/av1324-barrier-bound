import sympy as sp, mpmath as mp, json, time, math
from fractions import Fraction as F

class Ival:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        if hi is None: hi = lo
        self.lo = lo; self.hi = hi
    def __add__(self, o):
        if not isinstance(o, Ival): o = Ival(o)
        return Ival(self.lo + o.lo, self.hi + o.hi)
    def __radd__(self, o): return self.__add__(o)
    def __sub__(self, o):
        if not isinstance(o, Ival): o = Ival(o)
        return Ival(self.lo - o.hi, self.hi - o.lo)
    def __neg__(self): return Ival(-self.hi, -self.lo)
    def __mul__(self, o):
        if not isinstance(o, Ival):
            return Ival(self.lo * o, self.hi * o) if o >= 0 else Ival(self.hi * o, self.lo * o)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Ival(min(p), max(p))
    def __rmul__(self, o): return self.__mul__(o)
    def abs_max(self): return max(abs(self.lo), abs(self.hi))

def poly_to_terms(expr, syms):
    p = sp.Poly(sp.expand(expr), *syms)
    den_lcm = 1
    for c in p.coeffs():
        r = sp.Rational(c)
        den_lcm = sp.ilcm(den_lcm, r.q)
    terms = []
    g = 0
    for mon, c in p.terms():
        ci = int(sp.Rational(c) * den_lcm)
        g = sp.igcd(g, abs(ci))
        terms.append((list(mon), ci))
    if g > 1:
        terms = [(m, c // g) for m, c in terms]
    return terms

def diff_terms(terms, idx):
    out = []
    for m, c in terms:
        if m[idx] > 0:
            nm = list(m); nm[idx] -= 1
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
                if bj: r[i + j] += ai * bj
    return r

def eval_along_line_ival(terms, u0, s, hz):
    nvar = len(u0)
    max_p = [0] * nvar
    for m, _ in terms:
        for i, e in enumerate(m):
            if e > max_p[i]: max_p[i] = e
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
    for i in range(nvar): D_tot *= Dpows[i][max_p[i]]
    coeffs = []
    for m, c in terms:
        sc = c
        for i, e in enumerate(m):
            rem = max_p[i] - e
            if rem: sc *= Dpows[i][rem]
        p = [sc]
        for i, e in enumerate(m):
            if e: p = p1_mul_int(p, pows[i][e])
        if len(p) > len(coeffs): coeffs.extend([0] * (len(p) - len(coeffs)))
        for k, ck in enumerate(p): coeffs[k] += ck
    if not coeffs: return Ival(F(0))
    deg = len(coeffs) - 1
    hn, hd = hz.numerator, hz.denominator
    hd_pows = [1]
    for _ in range(deg): hd_pows.append(hd_pows[-1] * hd)
    lo_int = coeffs[0] * hd_pows[deg]
    hi_int = lo_int
    hn_p = 1
    for k in range(1, deg + 1):
        hn_p *= hn
        ck = coeffs[k]
        if ck == 0: continue
        term = ck * hn_p * hd_pows[deg - k]
        if k % 2 == 0:
            if term > 0: hi_int += term
            else: lo_int += term
        else:
            ab = abs(term)
            lo_int -= ab; hi_int += ab
    den = D_tot * hd_pows[deg]
    return Ival(F(lo_int, den), F(hi_int, den))

def eval_poly_ival(terms, vals):
    nvar = len(vals)
    max_p = [0] * nvar
    for m, _ in terms:
        for i, e in enumerate(m):
            if e > max_p[i]: max_p[i] = e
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
            if e == 1: pv.append((lo0, hi0))
            elif e % 2 == 1: pv.append((lo0**e, hi0**e))
            elif lo0 >= 0: pv.append((lo0**e, hi0**e))
            elif hi0 <= 0: pv.append((hi0**e, lo0**e))
            else: pv.append((0, max(lo0**e, hi0**e)))
        pows.append(pv)
        Dpows.append(dp)
    D_tot = 1
    for i in range(nvar): D_tot *= Dpows[i][max_p[i]]
    acc_lo = 0; acc_hi = 0
    for m, c in terms:
        sc = c
        for i, e in enumerate(m):
            rem = max_p[i] - e
            if rem: sc *= Dpows[i][rem]
        tlo, thi = (sc, sc)
        for i, e in enumerate(m):
            if e:
                a, b = pows[i][e]
                p1, p2, p3, p4 = tlo*a, tlo*b, thi*a, thi*b
                tlo = min(p1, p2, p3, p4); thi = max(p1, p2, p3, p4)
        acc_lo += tlo; acc_hi += thi
    return Ival(F(acc_lo, D_tot), F(acc_hi, D_tot))

def to_dyadic_mp(val, bits=44):
    if val == 0: return F(0)
    av = abs(val)
    exp = int(mp.floor(mp.log(av, 2)))
    shift = bits - 1 - exp
    if shift >= 0:
        den = 1 << shift
        return F(int(mp.nint(val * den)), den)
    else:
        mul = 1 << (-shift)
        return F(int(mp.nint(val / mul)) * mul, 1)

def ceil_dyadic_rat(r, bits=8):
    rf = float(r)
    if rf <= 0.0: return F(1, 1 << 40)
    exp = int(math.floor(math.log2(rf)))
    shift = bits - 1 - exp
    if shift >= 0:
        den = 1 << shift
        return F(int(math.ceil(rf * den)) + 1, den)
    else:
        mul = 1 << (-shift)
        return F((int(math.ceil(rf / mul)) + 1) * mul, 1)

def quantize_dz(dz_f):
    exp = int(math.floor(math.log10(dz_f)))
    shift = max(0, 1 - exp)
    den = 10 ** shift
    num = max(1, int(math.floor(dz_f * den)))
    return F(num, den)

def build_krawczyk_cert(xp, xq, sp_num, sp_den, z_cert_num, z_cert_den, outpath):
    t0 = time.time()
    xv = sp.Rational(xp, xq); s1v = sp.Rational(sp_num, sp_den); dv = s1v - xv
    z, v, T, D, U = sp.symbols('z v T D U')
    eqU = sp.expand((1 - xv*z*U)*(U - 1 - z*U - dv*xv*z**2*U) - xv**2*z**2*U**2)
    LA_sym = sp.Symbol('LA')
    LB1_expr = z*(1 - xv*z)/(1 - xv*z - v*z) * (1 + LA_sym)
    LB2_expr = xv*z/(1 - xv*z) * LB1_expr
    eqLA = LA_sym - (LB1_expr + xv*s1v*z*LB1_expr + xv**2*z*LB2_expr + xv**2*z*(LA_sym - (U - 1))/v + xv*z*(LA_sym - (U - 1)))
    LA_expr = sp.cancel(sp.solve(eqLA, LA_sym)[0])
    LB1_sub = sp.cancel(LB1_expr.subs(LA_sym, LA_expr))
    LB2_sub = sp.cancel(LB2_expr.subs(LA_sym, LA_expr))
    Phi0 = xv*z*(1/((1 - xv*z*T)*(1 - xv*z*U)) - 1)
    Phi = Phi0 + dv*xv*z**2
    kappa = 1 - z - Phi
    B1_expr = z*T*(1 + dv*xv*z*LB1_sub) / kappa
    B2_expr = (xv*z*B1_expr + dv*xv*z**2*T*LB2_sub) / (kappa - xv*z)
    A_expr = T - v*(B1_expr + B2_expr)
    term_U = 1/(1 - xv*z*U) - 1 - xv*z*U
    eqA = A_expr - (1 + z*T + (z + Phi)*A_expr + xv*s1v*z*B1_expr + xv**2*z*B2_expr
                    + xv*z*(A_expr - D) + xv**2*z*(A_expr - D)/v
                    + term_U + dv*xv*z**2*T*LA_expr - U*Phi0)
    P_num, _ = sp.fraction(sp.together(eqA))
    facs = sp.factor_list(P_num)[1]
    P = [f for f, e in facs if sp.Poly(f, T).degree() == 3][0]
    PT = sp.diff(P, T); Pv = sp.diff(P, v)

    u2 = 1 + xv * s1v
    d2 = 4 + 2 * xv * s1v
    vb, Tb, Db, Ub = sp.symbols('vb Tb Db Ub')
    subs_map = {
        v: xv**2 * z + z**2 * vb,
        T: 1 + 2*z + z**2 * Tb,
        D: 1 + 2*z + d2 * z**2 + z**3 * Db,
        U: 1 + z + u2 * z**2 + z**3 * Ub,
    }
    def strip_z(expr):
        poly = sp.Poly(sp.expand(expr), z)
        min_d = min(m[0] for m in poly.monoms())
        return min_d, sp.expand(expr / z**min_d)
    dU, gU = strip_z(eqU.subs(subs_map))
    dP, gP = strip_z(P.subs(subs_map))
    dPT, gPT = strip_z(PT.subs(subs_map))
    dPv, gPv = strip_z(Pv.subs(subs_map))
    assert (dU, dP, dPT, dPv) == (3, 6, 4, 4)

    sol0_list = sp.solve([gU.subs(z, 0), gP.subs(z, 0), gPT.subs(z, 0), gPv.subs(z, 0)], [vb, Tb, Db, Ub], dict=True)
    w0 = None
    for s in sol0_list:
        if len(s) == 4:
            J0 = sp.Matrix([[sp.diff(fn, vr).subs(z, 0).subs(s) for vr in (vb, Tb, Db, Ub)] for fn in (gU, gP, gPT, gPv)])
            if J0.det() != 0:
                w0 = [F(sp.Rational(s[vr]).p, sp.Rational(s[vr]).q) for vr in (vb, Tb, Db, Ub)]
                break
    assert w0 is not None
    print(f"({xp}/{xq}, {sp_num}/{sp_den}) non-deg z=0 root: {w0} (built in {time.time()-t0:.1f}s)", flush=True)

    syms = (z, vb, Tb, Db, Ub)
    g_list = [gU, gP, gPT, gPv]
    g_terms = [poly_to_terms(fn, syms) for fn in g_list]
    J_terms = [[diff_terms(g_terms[i], j + 1) for j in range(4)] for i in range(4)]
    dJw_terms = [[[diff_terms(J_terms[i][j], k + 1) for k in range(4)] for j in range(4)] for i in range(4)]

    def terms_to_expr(terms):
        e = sp.Integer(0)
        for m, c in terms:
            t = sp.Integer(c)
            for i, p in enumerate(m):
                if p: t *= syms[i]**p
            e += t
        return e
    g_int_exprs = [terms_to_expr(gt) for gt in g_terms]
    mp.mp.dps = 35
    f_num = [sp.lambdify(syms, fn, 'mpmath') for fn in g_int_exprs]
    fz_num = [sp.lambdify(syms, sp.diff(fn, z), 'mpmath') for fn in g_int_exprs]
    J_num = [[sp.lambdify(syms, sp.diff(fn, vr), 'mpmath') for vr in (vb, Tb, Db, Ub)] for fn in g_int_exprs]

    def solve_at(zf, guess):
        cur = mp.matrix(guess)
        for _ in range(18):
            fv = mp.matrix([fn(zf, cur[0], cur[1], cur[2], cur[3]) for fn in f_num])
            Jm = mp.matrix([[J_num[i][j](zf, cur[0], cur[1], cur[2], cur[3]) for j in range(4)] for i in range(4)])
            step = mp.lu_solve(Jm, fv)
            cur -= step
            if mp.norm(step) < mp.mpf('1e-28'): break
        return [cur[i] for i in range(4)]

    def check_lin_krawczyk(za, zb, w_mid_mp, rad_scale=F(3, 1)):
        z_mid = (za + zb) / 2
        hz = (zb - za) / 2
        w_mid = [to_dyadic_mp(c, 44) for c in w_mid_mp]
        zm = mp.mpf(z_mid.numerator) / mp.mpf(z_mid.denominator)
        Jm = mp.matrix([[J_num[i][j](zm, *w_mid_mp) for j in range(4)] for i in range(4)])
        Y_mp = Jm**-1
        Y = [[to_dyadic_mp(Y_mp[i, j], 36) for j in range(4)] for i in range(4)]
        if hz > 0:
            gz_mp = mp.matrix([fn(zm, *w_mid_mp) for fn in fz_num])
            s_mp = -(Y_mp * gz_mp)
            slope = [to_dyadic_mp(s_mp[i], 28) for i in range(4)]
        else:
            slope = [F(0)] * 4

        u0 = [z_mid] + w_mid
        u_slope = [F(1)] + slope
        f_iv = [eval_along_line_ival(g_terms[i], u0, u_slope, hz) for i in range(4)]
        Yf = []
        for i in range(4):
            s_acc = Ival(F(0))
            for j in range(4): s_acc = s_acc + Y[i][j] * f_iv[j]
            Yf.append(s_acc)
        rad = [ceil_dyadic_rat(max(Yf[i].abs_max() * rad_scale, F(1, 1 << 36)), 8) for i in range(4)]
        Iz = Ival(za, zb)
        w_env = [Ival(w_mid[k] - abs(slope[k])*hz - rad[k], w_mid[k] + abs(slope[k])*hz + rad[k]) for k in range(4)]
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
                s_acc = Ival(F(1) if i == j else F(0))
                for k in range(4): s_acc = s_acc - Y[i][k] * J_iv[k][j]
                row.append(s_acc)
            M_iv.append(row)
        norm_inf = max(sum(M_iv[i][j].abs_max() for j in range(4)) for i in range(4))
        if norm_inf >= F(85, 100):
            return None
        for i in range(4):
            rad_term = Ival(F(0))
            for j in range(4): rad_term = rad_term + M_iv[i][j] * Ival(-rad[j], rad[j])
            K_i = (-Yf[i]) + rad_term
            if not (K_i.lo > -rad[i] and K_i.hi < rad[i]):
                return None
        return (za, zb, w_mid, slope, rad, Y, float(norm_inf))

    z_cert = F(z_cert_num, z_cert_den)
    z_cur = F(0)
    w_cur = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in w0]
    steps = []
    junctions = []
    dz_f = 0.02

    while z_cur < z_cert:
        assert dz_f > 1e-11, f"Stuck at z={float(z_cur):.9f} after {len(steps)} steps"
        dz = quantize_dz(dz_f)
        z_next = z_cert if (z_cur + dz > z_cert) else (z_cur + dz)
        zm_f = (mp.mpf(z_cur.numerator)/mp.mpf(z_cur.denominator) + mp.mpf(z_next.numerator)/mp.mpf(z_next.denominator)) / 2
        try:
            w_mid_mp = solve_at(zm_f, w_cur)
        except Exception:
            dz_f *= 0.5; continue
        res = check_lin_krawczyk(z_cur, z_next, w_mid_mp)
        if res is None:
            dz_f *= 0.55; continue
        za, zb, w_mid, slope, rad, Y, nrm = res
        hz = (zb - za) / 2
        jres_save = None
        if len(steps) == 0:
            if not all(abs(w0[i] - (w_mid[i] - slope[i]*hz)) < rad[i] for i in range(4)):
                dz_f *= 0.55; continue
        else:
            pza, pzb, pw, ps, pr, _, _ = steps[-1]
            phz = (pzb - pza) / 2
            prev_c = [pw[i] + ps[i]*phz for i in range(4)]
            cur_c = [w_mid[i] - slope[i]*hz for i in range(4)]
            inter_lo = [max(prev_c[i] - pr[i], cur_c[i] - rad[i]) for i in range(4)]
            inter_hi = [min(prev_c[i] + pr[i], cur_c[i] + rad[i]) for i in range(4)]
            if not all(inter_lo[i] < inter_hi[i] for i in range(4)):
                dz_f *= 0.55; continue
            w_junc_mp = solve_at(mp.mpf(z_cur.numerator)/mp.mpf(z_cur.denominator), w_cur)
            jres = check_lin_krawczyk(z_cur, z_cur, w_junc_mp, rad_scale=F(2, 1))
            if jres is None:
                dz_f *= 0.55; continue
            _, _, jw, _, jr, _, _ = jres
            if not all(jw[i] - jr[i] >= inter_lo[i] and jw[i] + jr[i] <= inter_hi[i] for i in range(4)):
                dz_f *= 0.55; continue
            jres_save = jres
        steps.append(res)
        if jres_save is not None: junctions.append(jres_save)
        w_cur = solve_at(mp.mpf(z_next.numerator)/mp.mpf(z_next.denominator), w_mid_mp)
        z_cur = z_next
        if nrm < 0.35:
            dz_f = min(dz_f * 1.4, 0.025)
        if len(steps) % 10 == 0 or len(steps) > 48 or z_cur == z_cert:
            print(f"  step {len(steps):3d}: z=[{float(za):.7f}, {float(zb):.7f}] dz={float(zb-za):.7f} norm={nrm:.4f} D_end={1+2*float(zb)+float(d2)*float(zb)**2+float(zb)**3*float(w_cur[2]):.6f}", flush=True)

    def f2s(fr): return [fr.numerator, fr.denominator]
    def pack(s):
        za, zb, w_mid, slope, rad, Y, _ = s
        return {
            "za": f2s(za), "zb": f2s(zb),
            "w_mid": [f2s(c) for c in w_mid],
            "slope": [f2s(c) for c in slope],
            "rad": [f2s(c) for c in rad],
            "Y": [[f2s(Y[i][j]) for j in range(4)] for i in range(4)],
        }
    cert = {
        "x": [xp, xq], "s1": [sp_num, sp_den],
        "z_cert": [z_cert_num, z_cert_den],
        "u2": [int(sp.Rational(u2).p), int(sp.Rational(u2).q)],
        "d2": [int(sp.Rational(d2).p), int(sp.Rational(d2).q)],
        "w0": [f2s(c) for c in w0],
        "g_terms": g_terms,
        "steps": [pack(s) for s in steps],
        "junctions": [pack(s) for s in junctions],
    }
    with open(outpath, 'w') as fout:
        json.dump(cert, fout)
    print(f"SAVED {outpath}: {len(steps)} linear-Krawczyk steps + {len(junctions)} junctions covering [0, {z_cert_num}/{z_cert_den}] in {time.time()-t0:.1f}s!\n", flush=True)

build_krawczyk_cert(3, 4, 21, 25, 17859, 100000, "/srv/work/pc-main/av1324-barrier-bound/data/krawczyk_34_2125.json")
build_krawczyk_cert(149, 200, 837, 1000, 7173, 40000, "/srv/work/pc-main/av1324-barrier-bound/data/krawczyk_149200_8371000.json")
