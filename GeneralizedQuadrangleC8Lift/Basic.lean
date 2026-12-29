/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.PlanarFive
public import GeneralizedQuadrangleC8Lift.PlanarPrime
public import GeneralizedQuadrangleC8Lift.PlOnly
public import GeneralizedQuadrangleC8Lift.Witnesses

/-!
# Proved library for `generalized-quadrangle-c8-lift`

Every theorem frozen in `Challenge.lean` is proved, under the same name and statement, in the
modules imported here:

* `Defs`: the definitions (identical to `Challenge.lean`).
* `Cycle` proves adjacency facts for `BΓ₄` and the lifting criterion `c8_of_closed_walk`.
  For functions of `p₁, l₁` alone over a commutative ring, the walk lifts to an `8`-cycle
  if all three holonomies vanish, consecutive point first coordinates and consecutive line
  first coordinates differ cyclically, and each diagonal pair differs in coordinate one or two.
* `Quadrangle`: `quadrangleLift_contains_C8_of_not_planar`,
  `quadrangleLift_contains_C8_of_quadratic`, `quadrangleLift_contains_C8`,
  `biaffineQuadrangleLift_iso`, `biaffineQuadrangleLift_contains_C8`.
* `PlanarFive`: `planarFunctionsQuadratic_five`, `quadrangleLift_five_contains_C8`,
  `biaffineQuadrangleLift_five_contains_C8`.
* `PlanarPrime`: `planarFunctionsQuadratic_all_odd_prime` (unconditional proof of
  `PlanarFunctionsQuadratic p` for every odd prime `p ≥ 3` via elementary arithmetic in
  `ℤ[X] / (Φ_p(X))`, inspired by the degree bound of Beierle and Beyne, `arXiv:2407.04570`),
  `quadrangleLift_contains_C8_unconditional`, and
  `biaffineQuadrangleLift_contains_C8_unconditional`.
* `PlOnly`: `c8_of_closed_walk_sep`, `plOnly_contains_C8_of_ringChar_two`, and
  `wengerType_contains_C8` (closed-walk holonomy lifting and structured `(p₁, l₁)`-only
  `BΓ₄` families that always contain `C₈`).
* `TwinBlowup` and `Witnesses`: `twinBlowup_not_contains_C8` and explicit `C₈`-free
  `(p₁, l₁)`-only `BΓ₄` graphs at `q ∈ {13, 17, 19, 23, 25, 27}` (`exists_c8_free_plOnly_13`
  through `exists_c8_free_plOnly_27`).

All 21 compared theorems are proved in pure-kernel Lean 4 with zero remaining external
hypotheses: `PlanarPrime` proves `PlanarFunctionsQuadratic p` for every odd prime `p ≥ 3`. This supplies
the classification premise of `quadrangleLift_contains_C8` and `biaffineQuadrangleLift_contains_C8`,
which apply to every prime `p ≥ 5` and every `g : F_p² → F_p`.

Generated and checked by AI systems.
-/
