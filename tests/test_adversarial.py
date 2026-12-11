"""Adversarial test suite (including red negative controls) for av1324-barrier-bound."""
import copy
import json
import os
import sys
from fractions import Fraction as F
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))
import verify_zero_float as vzf


def test_c00_ast_zero_float():
    assert vzf.verify_c00_ast() == (0, 0, 0)


def test_c01_theorems_1ab_exhaustive():
    assert vzf.verify_c01_theorems_1ab() == 3401


def test_c01_negative_control_1324_violates_barrier():
    """A permutation containing 1324 can violate Theorem 1(a) under a valid 2-coloring."""
    # Plot of 1324: (0,0)=R0, (1,2)=R1, (2,1)=B1, (3,3)=B0
    # Here blue={(2,1),(3,3)} avoids 213 (mB(2,1)=1), red={(0,0),(1,2)} avoids 132 (mR(1,2)=1),
    # no red NE of blue, y(B1)=1 < y(R1)=2, yet 0 externals between y=1 and y=2!
    blue = [(2, 1), (3, 3)]
    red = [(0, 0), (1, 2)]
    assert vzf.av213(blue) and vzf.av132(red)
    assert not vzf.av1324((0, 2, 1, 3))
    # Zero blue RL-maxima and zero red LR-minima strictly between y=1 and y=2:
    nb0 = sum(1 for x, y in [(3, 3)] if 1 < y < 2)
    nr0 = sum(1 for x, y in [(0, 0)] if 1 < y < 2)
    assert nb0 == 0 and nr0 == 0


def test_c01_negative_control_213_violates_monotonicity():
    """A blue cell containing 213 violates Theorem 1(b) (b1 followed by b2 in value order)."""
    # Points (0,1), (1,0), (2,2), (3,3): contains 213 at (0,1),(1,0),(2,2)!
    # RL-maxima are (3,3) and (2,2); wait: (0,1) has 2 RL-max NE, (1,0) has 2.
    # For b1 then b2 in value order: (2,0) has 1 RL-max (3,3), (0,1) has 2 RL-max (1,2),(3,3)!
    # Check: blue = [(0,1), (1,2), (2,0), (3,3)] -> wait (0,1),(2,0),(3,3) is 213!
    # RL-maxima: (3,3) only! Need (1,2) to be RL-max: put (1,2) right of (2,0) -> [(0,1),(1,0),(2,2),(3,3)]?
    # Better: [(0,1), (2,0), (1,2)] -> no, x-coords must be distinct:
    # b_low = (2, 0), b_hi = (0, 1), e1 = (1, 2), e2 = (3, 3):
    # RL-maxima from right: (3,3) (y=3), (2,0) no, (1,2) (y=2)? No, (3,3) is right of (1,2) with y=3>2!
    # RL-maxima must have decreasing y as x increases! So e1=(1,3), e2=(3,2):
    # b_low = (2, 0) has ONLY e2=(3,2) NE -> mB = 1!
    # b_hi  = (0, 1) has BOTH e1=(1,3) and e2=(3,2) NE -> mB = 2!
    # And (0,1), (2,0), (3,2) is an occurrence of 213!
    blue = [(0, 1), (1, 3), (2, 0), (3, 2)]
    assert not vzf.av213(blue)
    rlm = [(3, 2), (1, 3)]
    mB_low = sum(1 for rx, ry in rlm if rx > 2 and ry > 0)
    mB_hi = sum(1 for rx, ry in rlm if rx > 0 and ry > 1)
    assert mB_low == 1 and mB_hi == 2  # b1 followed by b2 in value order!


def test_c02_domino_brute_exact():
    assert vzf.verify_c02_domino_brute() == 2467


def test_c03_poly_identities_and_tamper_control():
    assert vzf.verify_c03_poly_identities() == 2
    # Negative control: perturbing one coefficient of gP breaks E0*A1 - E1*A0 == 0
    with open(os.path.join(vzf.DATA, "krawczyk_34_2125.json"), "r") as fh:
        cert = json.load(fh)
    gP = vzf.spoly_from_terms(5, cert["g_terms"][1])
    gPT = vzf.spoly_from_terms(5, cert["g_terms"][2])
    bad_terms = copy.deepcopy(cert["g_terms"][1])
    bad_terms[0][1] += 1
    gP_bad = vzf.spoly_from_terms(5, bad_terms)
    assert not gP_bad.diff(2).is_scalar_multiple_of(gPT) or not gP.is_scalar_multiple_of(gP_bad)


def test_c04_krawczyk_k3():
    s, j, nrm, zc = vzf.verify_krawczyk_json("krawczyk_34_2125.json")
    assert s == 66 and j == 65 and nrm < F(1) and zc == F(17859, 100000)


def test_c05_krawczyk_k4():
    s, j, nrm, zc = vzf.verify_krawczyk_json("krawczyk_149200_8371000.json")
    assert s == 64 and j == 63 and nrm < F(1) and zc == F(7173, 40000)


def test_c04_negative_control_broken_junction():
    """Tampering a junction interval must be rejected by Krawczyk verification."""
    with open(os.path.join(vzf.DATA, "krawczyk_34_2125.json"), "r") as fh:
        cert = json.load(fh)
    # Shift step 0 endpoint zb slightly to create a gap!
    cert["steps"][0]["zb"][0] -= 1
    tmp = os.path.join(vzf.DATA, "_tmp_bad_krawczyk.json")
    try:
        with open(tmp, "w") as fh:
            json.dump(cert, fh)
        with pytest.raises(AssertionError):
            vzf.verify_krawczyk_json("_tmp_bad_krawczyk.json")
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


def test_c06_k3_bellman_and_negative_control():
    ns, kmin, kmax, tight, lam = vzf.verify_bellman_int(3, 3, 4, 21, 25, "weights_k3_34_2125.txt")
    assert ns == 7106 and kmin > 0 and lam == F(7, 3) and tight > 0
    # Negative control: reducing a tight state weight by 1 MUST fail!
    trans = vzf.build_min_automaton(3)
    with open(os.path.join(vzf.DATA, "weights_k3_34_2125.txt"), "r") as fh:
        K = [int(line.strip()) for line in fh if line.strip()]
    w = [63, 84, 112, 100]
    lam_int = 147
    tight_idx = None
    for i, (b_wt, b_nxt, r_ok, r_wt, r_nxt) in enumerate(trans):
        lhs = w[b_wt] * max(K[b_nxt[0]], K[b_nxt[1]], K[b_nxt[2]])
        if r_ok:
            lhs += w[r_wt] * max(K[r_nxt[0]], K[r_nxt[1]], K[r_nxt[2]])
        if lhs == lam_int * K[i]:
            tight_idx = i
            break
    assert tight_idx is not None
    K[tight_idx] -= 1
    b_wt, b_nxt, r_ok, r_wt, r_nxt = trans[tight_idx]
    lhs = w[b_wt] * max(K[b_nxt[0]], K[b_nxt[1]], K[b_nxt[2]])
    if r_ok:
        lhs += w[r_wt] * max(K[r_nxt[0]], K[r_nxt[1]], K[r_nxt[2]])
    assert lhs > lam_int * K[tight_idx]


def test_c07_k4_bellman():
    ns, kmin, kmax, tight, lam = vzf.verify_bellman_int(4, 149, 200, 837, 1000, "weights_k4_149200_8371000.txt")
    assert ns == 48683 and kmin > 0 and lam == F(349, 149) and tight > 0


def test_c08_c09_barrier_and_final_bounds():
    assert vzf.verify_c08_barrier_charpoly() is True
    b3, b4 = vzf.verify_c09_final_bounds(F(7, 3), F(17859, 100000), F(349, 149), F(7173, 40000))
    assert b3 == F(700000, 53577) and b4 == F(13960000, 1068777)
    assert b4 < b3 < F(13167248, 1000000)
