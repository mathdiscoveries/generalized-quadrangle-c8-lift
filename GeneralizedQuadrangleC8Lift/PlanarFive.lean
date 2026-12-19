/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.Quadrangle

/-!
# The planar-function theorem over `F₅`, and the quadrangle-lift obstruction unconditionally at `p = 5`

`planarFunctionsQuadratic_five` proves `PlanarFunctionsQuadratic 5` by a kernel computation:
a planar `f` is normalised to `h x = f x - f 0 - (f 1 - f 0) x`, which vanishes at `0` and
`1` and is again planar, so `h = nf5 (h 2) (h 3) (h 4)`; `nf5_check` checks all `125`
triples by `decide +kernel`. With it, the prime-field quadrangle-lift obstruction holds at
`p = 5` with no external hypothesis (`quadrangleLift_five_contains_C8`,
`biaffineQuadrangleLift_five_contains_C8`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

open SimpleGraph

/-- The function `F₅ → F₅` with values `0, 0, y₂, y₃, y₄` at `0, 1, 2, 3, 4`. -/
def nf5 (y₂ y₃ y₄ : ZMod 5) (x : ZMod 5) : ZMod 5 :=
  if x = 2 then y₂ else if x = 3 then y₃ else if x = 4 then y₄ else 0

/-- Kernel check: every planar function `F₅ → F₅` vanishing at `0` and `1` is
`α (x² - x)` with `α ≠ 0`. -/
theorem nf5_check : ∀ y₂ y₃ y₄ : ZMod 5,
    (∀ s : ZMod 5, s ≠ 0 → ∀ x x' : ZMod 5,
      nf5 y₂ y₃ y₄ (x + s) - nf5 y₂ y₃ y₄ x = nf5 y₂ y₃ y₄ (x' + s) - nf5 y₂ y₃ y₄ x' →
        x = x') →
    ∃ α : ZMod 5, α ≠ 0 ∧ ∀ x : ZMod 5, nf5 y₂ y₃ y₄ x = α * (x * x - x) := by
  decide +kernel

theorem zmod_five_cases : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  decide

theorem nf5_vals : ∀ y₂ y₃ y₄ : ZMod 5,
    nf5 y₂ y₃ y₄ 0 = 0 ∧ nf5 y₂ y₃ y₄ 1 = 0 ∧ nf5 y₂ y₃ y₄ 2 = y₂ ∧
    nf5 y₂ y₃ y₄ 3 = y₃ ∧ nf5 y₂ y₃ y₄ 4 = y₄ := by
  decide

/-- The planar-function theorem over `F₅`: every planar function `F₅ → F₅` is quadratic. -/
theorem planarFunctionsQuadratic_five : PlanarFunctionsQuadratic 5 := by
  intro f hf
  obtain ⟨h, hh⟩ : ∃ h : ZMod 5 → ZMod 5, ∀ x, h x = f x - f 0 - (f 1 - f 0) * x :=
    ⟨_, fun _ => rfl⟩
  have h0 : h 0 = 0 := by rw [hh]; ring
  have h1 : h 1 = 0 := by rw [hh]; ring
  have hv := nf5_vals (h 2) (h 3) (h 4)
  have hn : ∀ x, h x = nf5 (h 2) (h 3) (h 4) x := by
    intro x
    rcases zmod_five_cases x with rfl | rfl | rfl | rfl | rfl
    · rw [h0, hv.1]
    · rw [h1, hv.2.1]
    · exact hv.2.2.1.symm
    · exact hv.2.2.2.1.symm
    · exact hv.2.2.2.2.symm
  obtain ⟨α, hα, hq⟩ := nf5_check (h 2) (h 3) (h 4) (fun s hs x x' e => by
    apply (hf s hs).1
    beta_reduce
    simp only [← hn] at e
    simp only [hh] at e
    linear_combination e)
  refine ⟨α, f 1 - f 0 - α, f 0, hα, fun x => ?_⟩
  have e := hq x
  rw [← hn, hh] at e
  linear_combination e

/-- Prime-field quadrangle-lift obstruction at `p = 5`, unconditionally. -/
theorem quadrangleLift_five_contains_C8 (g : ZMod 5 → ZMod 5 → ZMod 5) :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift 5 g) :=
  quadrangleLift_contains_C8 5 Nat.prime_five le_rfl planarFunctionsQuadratic_five g

/-- Prime-field quadrangle-lift obstruction for the lift of the biaffine part of `W(5)`,
unconditionally. -/
theorem biaffineQuadrangleLift_five_contains_C8 (g : ZMod 5 → ZMod 5 → ZMod 5) :
    (SimpleGraph.cycleGraph 8).IsContained (biaffineQuadrangleLift 5 g) :=
  biaffineQuadrangleLift_contains_C8 5 Nat.prime_five le_rfl planarFunctionsQuadratic_five g

end GeneralizedQuadrangleC8Lift
