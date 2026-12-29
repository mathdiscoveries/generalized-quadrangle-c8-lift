# Outside-Lean Barriers (`GeneralizedQuadrangleC8Lift`)

**Outside-Lean barriers: 0. External hypotheses: 0.**

All 21 compared theorems in `Challenge.lean` are proved in pure-kernel Lean 4 + Mathlib
(`0 sorry` outside `Challenge.lean`, `allow_native_decide: false`, standard axioms
`{propext, Classical.choice, Quot.sound}` only), with **zero** remaining outside-Lean
barriers or unproved external hypotheses:

- **19 of 21 compared theorems are unconditionally stated and proved in the Lean 4 kernel**, including:
  - The complete prime-field planar-function classification (`planarFunctionsQuadratic_all_odd_prime`: `PlanarFunctionsQuadratic p` for every odd prime `p ≥ 3`, proved in `PlanarPrime.lean` via elementary arithmetic in `ℤ[X] / (Φ_p(X))` following the algebraic degree-bound method of Beierle and Beyne, `arXiv:2407.04570`);
  - Both unconditional all-prime lift-obstruction main theorems (`quadrangleLift_contains_C8_unconditional` and `biaffineQuadrangleLift_contains_C8_unconditional`) for every prime `p ≥ 5` and every `g : F_p² → F_p`;
  - Step 1 (`quadrangleLift_contains_C8_of_not_planar`) and Step 3 (`quadrangleLift_contains_C8_of_quadratic`) of the prime-field quadrangle-lift obstruction;
  - The graph isomorphism (`biaffineQuadrangleLift_iso`) between the biaffine generalized quadrangle lift `BΓ₄(ℤ/pℤ; p₁l₁, p₁l₂, g(p₁, l₁))` and `BΓ₄(ℤ/pℤ; p₁l₁, p₁l₁², g(l₁, p₁))` for every `p : ℕ`;
  - The `p = 5` planar-function classification (`planarFunctionsQuadratic_five`) and both unconditional `p = 5` lift-obstruction theorems (`quadrangleLift_five_contains_C8`, `biaffineQuadrangleLift_five_contains_C8`);
  - The general closed-walk holonomy `C₈`-containment criterion (`c8_of_closed_walk_sep`) and both finite-field (`|F| ≥ 4`) structured `(p₁, l₁)`-only `BΓ₄` containment theorems (`plOnly_contains_C8_of_ringChar_two` in characteristic `2` and `wengerType_contains_C8` for generalized Wenger graphs);
  - The general twin blow-up `C₈`-freeness criterion (`twinBlowup_not_contains_C8`) and all six explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witnesses at `q ∈ {13, 17, 19, 23, 25, 27}` (`exists_c8_free_plOnly_13` through `exists_c8_free_plOnly_27`).
- **2 of 21 compared theorems (`quadrangleLift_contains_C8` and `biaffineQuadrangleLift_contains_C8`)** are preserved verbatim for backward compatibility with the earlier parameterized API taking `PlanarFunctionsQuadratic p`. Their classification premise `PlanarFunctionsQuadratic p` is now proved unconditionally in the Lean 4 kernel for every odd prime `p ≥ 3` by `planarFunctionsQuadratic_all_odd_prime`, yielding `quadrangleLift_contains_C8_unconditional` and `biaffineQuadrangleLift_contains_C8_unconditional` for every prime `p ≥ 5` and every `g : F_p² → F_p` with zero external hypotheses.

## Discharged Prior Barrier

### `GeneralizedQuadrangleC8Lift.PlanarFunctionsQuadratic` (Discharged)

- **Former class:** `external_literature_not_in_mathlib` (discharged in `GeneralizedQuadrangleC8Lift/PlanarPrime.lean`)
- **Theorem discharging it:** `GeneralizedQuadrangleC8Lift.planarFunctionsQuadratic_all_odd_prime`
- **Historical & method references:**
  - David Gluck, *A note on permutation polynomials and finite geometries*, Discrete Mathematics **80** (1990), no. 1, 97–100 (`doi:10.1016/0012-365X(90)90299-W`, Zbl 0699.51008).
  - Yutaka Hiramine, *A conjecture on affine planes of prime order*, Journal of Combinatorial Theory, Series A **52** (1989), no. 1, 44–50 (`doi:10.1016/0097-3165(89)90060-5`, Zbl 0696.51004).
  - Lajos Rónyai and Tamás Szőnyi, *Planar functions over finite fields*, Combinatorica **9** (1989), no. 3, 315–320 (`doi:10.1007/BF02125898`, Zbl 0692.05014).
  - Christof Beierle and Tim Beyne, *A degree bound for planar functions*, accepted by *Combinatorial Theory* (`https://arxiv.org/abs/2407.04570`, 2025).
