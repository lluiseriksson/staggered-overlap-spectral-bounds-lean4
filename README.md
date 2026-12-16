# Non-Commutative Spectral Theory, Sharp Admissibility Thresholds, Exact Zero-Mode Brackets, and Combes-Thomas Locality for Adams and Hoelbling Staggered Overlap Dirac Operators

Author: **Lluis Eriksson** (Independent Researcher, Ostersund, Sweden, `editor@airr.science`)

Companion repository (`v1.0.0`) containing the frozen LaTeX manuscript and PDF (`paper/main.tex`, `paper/main.pdf`) together with all four independent formal and computational verification layers.

## Summary of Main Results

1. **Audit of Chreim, Hoelbling, and Zielinski (Phys. Rev. D 106, 094509, 2022):** Documents four distinct defects in the published analytic locality proof:
   - Analytic two-site test vector and finite-support `Z^2` Weyl sequence proving `inf spec((1/2){V_1, V_2}) <= -((sqrt(5)-2)/8) sin^2(2*phi) < 0` for arbitrarily small `eps = 2 sin(phi/2) > 0` (exact `k=0` Bloch fiber minimum `(1-sqrt(2))/4` at `q=8`, `lambda_min((V_1 V_2 V_3 V_4)_sym) = -1/16` on a `4^4` torus).
   - Explicit negative eigenvalues of `{I + M_12, I + M_34}` on `4^4` periodic tori and an exact rational `3x3` PSD matrix obstruction (`X = diag(0, 1/1600, 1)`, `Y = V^T V`, `V_{1,3} = -1/165000`) with `lambda_min(XY + YX) / ||[X, Y]||_op = -1.13135 < -1.13 < -1`.
   - Free-field (`eps = 0`) factor-of-3 violation of Eq. (3.48) on an explicit 2-periodic `M^(1) = +2` taste state for every `s in (1, 2)`.
   - Omitted coordinate summation over `mu in {1, 2, 3, 4}` in the triangle bound of Eqs. (3.53)-(3.56) (`12*r*eps` instead of `4*r*eps`).
2. **Three Universal Non-Commutative Operator Primitives:** Exact `Z_2 x Z_2` Hadamard-Parseval commutator identity, `S_d` operator-convexity with Lehmer inversion second moment `sigma_d^2 = d(d-1)(9d^2 - 5d + 10)/288` coupled to non-commutative telescoping SOS, and symmetric degree-1 polynomial square-root decomposition (`c_0 = (3 - sqrt(2))/2`) paired with a norm-convergent resolvent family and Young `s`-shift inequality.
3. **Gap-Free Admissibility Thresholds for All `r > 0`, `s in (0, 2)`:**
   - 4D Adams two-flavor (`r = 1, s = 1`): `eps < 0.063528` (exact rational `127/2000`, `1.715x` over CHZ's published unproved `1/27`; `5.23x` at `s = 1/2, 3/2`, rational `484/10000`; `4.59x` and `4.68x` at `(1.5, 0.25)` and `(2.0, 0.5)`).
   - 4D Hoelbling single-flavor (`r = 1, s = 1`): `eps < 0.057715` (exact rational `577/10000`, within `7.7%` of CHZ's published unproved `1/16` and `1.385x` above their sum-restored triangle value `1/24`; exceeding CHZ's formula by `1.16x` to `4.31x` at the six certified off-center parameter points of Table 2).
   - Sharpened upper spectral bounds: `v < 9.6` (Adams, `2.6x` tighter than `25`) and `v < 26.0` (Hoelbling, `1.9x` tighter than `49`).
4. **Exact Zero-Mode Brackets:** Closed-form `SU(2^k)` / `SU(2)` Clifford and decoupled self-dual `U(1)` `phi = pi/2` zero modes for both `A_2` and `A_1`, yielding `0.0635 < eps_*^(2f)(4,1,1) <= sqrt(2)`, `0.0577 < eps_*^(1f)(1,1) <= 1`, and `0.4143 < eps_*^(2f)(2,1,1) <= sqrt(2)`.
5. **Single-Axis Combes-Thomas Locality & Index Stability:** Upper-bound-independent `l_1` decay rate `(1/d) log(1 + sqrt(u)/(1+r))`, strictly dominating both CHZ and sharpened Legendre `l_1` rates at `d = 4, r = 1, s = 1`, together with gauge-covariant Lipschitz constant `L_A(d, r) / sqrt(u)` and topological index invariance.

## Four-Layer Verification

| Layer | Path | Scope |
|---|---|---|
| Layer 1 | `lean/` | Pure-`Init` Lean 4.36.0 (`0 Mathlib`, `0 sorry`, `0 Classical.choice`, `0 native_decide`). 24 audited theorems in `lean/AuditAxioms.lean` (14 axiom-free, 10 strictly within `{propext, Quot.sound}`). |
| Layer 2 | `src/exact_certificates.py` | AST-enforced zero-float exact rational verifier (`AST=(0,0,0)`): Mahonian DP for `sigma_d^2` and exact rational partition certificates at `41/100`, `127/2000`, `484/10000`, and `577/10000`. |
| Layer 3 | `src/interval_audit.py` | 85-digit outward-rounded `mpmath.iv` interval audit on uniform 600-interval partitions certifying all Table 2 entries and sampled Combes-Thomas dominance points. |
| Layer 4 | `src/lattice_verification.py`, `tests/test_suite.py` | Finite-lattice counterexamples, `SU(4)`/`SU(2)`/`U(1)` zero modes (`< 1e-12`), `L=4` random `SU(2)`/`SU(3)` checks, cross-block consistency, and AST check under `pytest -v -W error`. |

## Reproducibility

```bash
# Layer 1: Pure-Init Lean 4.36.0 build and axiom audit
cd lean && lake build --wfail && python3 check_axioms.py && cd ..

# Layers 2-4: Exact rational, 85-dps interval, and finite-lattice verification
pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 src/exact_certificates.py
python3 src/interval_audit.py
python3 src/lattice_verification.py
pytest -v -W error
```

## License

MIT License (see `LICENSE`).
