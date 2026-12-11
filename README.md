# Improved Upper Bound of 13.0617 on $\mathrm{gr}(\mathrm{Av}(1324))$

Official reproducible verification repository accompanying:

> **Lluís Eriksson**, *An Improved Upper Bound of 13.0617 on the Stanley–Wilf Limit of 1324-Avoiding Permutations via Depth-Monotone External Barriers and Exact Rational Continuation* (December 2026).

## Headline Certified Bounds

| Lookahead | Minimized States | $(x, s_1)$ | Exact $\lambda$ | Certified $z_{\mathrm{cert}}$ | Certified $\mathrm{gr}(\mathrm{Av}(1324))$ | Verification |
|---:|---:|---:|---:|---:|---:|---|
| Brignall $k=3$ (Oct 2026) | 2,244 | $(0.8632, 0.8632)$ | $2.15854$ | — | $13.167248$ | Prior record (`arXiv:2610.02535`) |
| **This work ($k=3$)** | **7,106** | $(3/4, 21/25)$ | $7/3$ | $17859/100000$ (66 boxes) | **$\le 700000/53577 < 13.065308$** | **Standalone `Init`-only Lean 4.36.0 + Zero-Float $\mathbb{Q}/\mathbb{Z}$** |
| **This work ($k=4$)** | **48,683** | $(149/200, 837/1000)$ | $349/149$ | $7173/40000$ (64 boxes) | **$\le 13960000/1068777 < 13.061659$** | **Zero-Float $\mathbb{Q}/\mathbb{Z}$ (`C00`–`C09`)** |
| $\infty$-lookahead floor | $\infty$ | $(0.715, 0.8300)$ | $2.39860$ | — | $\approx 13.0532$ | Exact closed-form barrier $\rho_{01} = \sqrt{(2+\sqrt{2})/(xs_1)}$ |

## Quick Verification

### 1. Pure-stdlib Zero-Float Python Verifier (`C00`–`C09`, zero third-party packages)
```bash
python3 src/verify_zero_float.py
pytest -v -W error tests/test_adversarial.py
```

### 2. Standalone `Init`-Only Lean 4.36.0 Kernel Verification (`0 Mathlib`, `0 sorryAx`, `0 native_decide`)
```bash
cd lean
lean -DwarningAsError=true BarrierTheory.lean -o BarrierTheory.olean
LEAN_PATH=. lean -DwarningAsError=true CertK3.lean -o CertK3.olean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```

## Repository Layout
- `paper/paper.tex`, `paper/figures/` — LaTeX manuscript and publication-grade vector PDF figures.
- `src/verify_zero_float.py` — Pure-stdlib exact `int`/`Fraction` verifier (`AST = (0, 0, 0)`, checks `C00`–`C09`).
- `src/gen_weights.cpp`, `src/gen_krawczyk.py`, `src/make_figures.py` — Certificate and figure generators.
- `data/` — Exact integer Bellman weight certificates (`weights_k3_34_2125.txt`, `weights_k4_149200_8371000.txt`) and exact rational Krawczyk continuation certificates (`krawczyk_34_2125.json`, `krawczyk_149200_8371000.json`).
- `lean/` — Standalone `Init`-only Lean 4.36.0 formalization (`BarrierTheory.lean`, `CertK3.lean`, `AuditAxioms.lean`).
- `tests/test_adversarial.py` — 12-test adversarial suite with red negative controls.
