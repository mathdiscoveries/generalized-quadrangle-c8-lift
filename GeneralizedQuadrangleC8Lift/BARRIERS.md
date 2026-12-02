# Outside-Lean Barriers (`GeneralizedQuadrangleC8Lift`)

All 18 compared theorems in `Challenge.lean` are proved in pure-kernel Lean 4 + Mathlib
(`0 sorry` outside `Challenge.lean`, `allow_native_decide: false`, standard axioms
`{propext, Classical.choice, Quot.sound}` only).

- **16 of 18 compared theorems are completely unconditional in the Lean 4 kernel**, including:
  - Step 1 (`quadrangleLift_contains_C8_of_not_planar`) and Step 3 (`quadrangleLift_contains_C8_of_quadratic`) of the prime-field quadrangle-lift obstruction;
  - The graph isomorphism (`biaffineQuadrangleLift_iso`) between the biaffine generalized quadrangle lift `BΓ₄(ℤ/pℤ; p₁l₁, p₁l₂, g(p₁, l₁))` and `BΓ₄(ℤ/pℤ; p₁l₁, p₁l₁², g(l₁, p₁))` for every `p : ℕ`;
  - The complete `p = 5` planar-function classification (`planarFunctionsQuadratic_five`) and both unconditional `p = 5` lift-obstruction theorems (`quadrangleLift_five_contains_C8`, `biaffineQuadrangleLift_five_contains_C8`);
  - The general closed-walk holonomy `C₈`-containment criterion (`c8_of_closed_walk_sep`) and both `n = 4` structured `BΓ₄` containment theorems (`plOnly_contains_C8_of_ringChar_two`, `wengerType_contains_C8`);
  - The general twin blow-up `C₈`-freeness criterion (`twinBlowup_not_contains_C8`) and all six explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witnesses at `q ∈ {13, 17, 19, 23, 25, 27}` (`exists_c8_free_plOnly_13` through `exists_c8_free_plOnly_27`).
- **2 of 18 compared theorems (`quadrangleLift_contains_C8` and `biaffineQuadrangleLift_contains_C8`)** take a single atomic cited external hypothesis (`PlanarFunctionsQuadratic p`).

## Cited External Hypothesis

### `GeneralizedQuadrangleC8Lift.PlanarFunctionsQuadratic`

- **Class:** `external_literature_not_in_mathlib`
- **Definition in `Challenge.lean`:**
  ```lean
  def PlanarFunctionsQuadratic (p : ℕ) : Prop :=
    ∀ f : ZMod p → ZMod p, IsPlanar f → IsQuadraticFunction f
  ```
- **Published citations:**
  - David Gluck, *A note on permutation polynomials and finite geometries*, Discrete Mathematics **80** (1990), no. 1, 97–100 (`doi:10.1016/0012-365X(90)90299-W`, Zbl 0699.51008).
  - Yutaka Hiramine, *A conjecture on affine planes of prime order*, Journal of Combinatorial Theory, Series A **52** (1989), no. 1, 44–50 (`doi:10.1016/0097-3165(89)90060-5`, Zbl 0696.51004).
  - Lajos Rónyai and Tamás Szőnyi, *Planar functions over finite fields*, Combinatorica **9** (1989), no. 3, 315–320 (`doi:10.1007/BF02125898`, Zbl 0692.05014).
- **Barrier:** The classification of planar functions over arbitrary odd prime fields `F_p` as quadratic polynomials is an independent classical theorem in finite geometry / permutation polynomials (relying on projective-plane / algebraic-curve or character-sum machinery) that is not currently in Mathlib. All original proof work for the prime-field lift obstruction (Steps 1 and 3, the biaffine quadrangle isomorphism, and the unconditional `p = 5` instance) is formalized directly in pure-kernel Lean 4; only this single atomic published theorem enters as an explicit parameter on `quadrangleLift_contains_C8` and `biaffineQuadrangleLift_contains_C8`.
- **Atomicity and quarantine:** `PlanarFunctionsQuadratic p` mentions only `IsPlanar` and `IsQuadraticFunction` on `ZMod p → ZMod p`; it says nothing about `bg4Graph`, `quadrangleLift`, `biaffineQuadrangleLift`, or `cycleGraph 8`. Only `quadrangleLift_contains_C8` and `biaffineQuadrangleLift_contains_C8` take it as a hypothesis; `planarFunctionsQuadratic_five` proves it unconditionally at `p = 5`.
