/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.Basic

/-!
# Sanity tests for the frozen statements

Kernel-checked named theorems, with no `sorry` and no `native_decide`:

* definition tests: for each definition of `Challenge.lean`, an affirmative instance and a
  rejected one;
* The witness tests check incidence and nonincidence in the `q = 13` twin blow-up and use
  `F25` and `F27` to witness the field orders `25` and `27`, respectively.
* hypothesis-satisfiability witnesses: for each frozen theorem `∀ b₁ … bₙ, C`, a theorem `∃ b₁, …, ∃ bₙ, True` over
  every binder, hypotheses included (plus parameterized-hypothesis variants for `PlanarFunctionsQuadratic`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift.Sanity

open GeneralizedQuadrangleC8Lift

/-! ### Definition tests -/

/-- `(1, 2, 3, 0)` lies on `[2, 0, 1, 3]` in `BΓ₄(F₅; p₁l₁, p₁l₁², p₁ + l₁)`. -/
theorem bg4Incident_example :
    bg4Incident (fun a b : ZMod 5 => a * b) (fun a b _ _ => a * b ^ 2)
      (fun a b _ _ _ _ => a + b) (1, 2, 3, 0) (2, 0, 1, 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `(1, 2, 3, 0)` is not on `[2, 0, 1, 4]` (the fourth equation fails). -/
theorem not_bg4Incident_example :
    ¬ bg4Incident (fun a b : ZMod 5 => a * b) (fun a b _ _ => a * b ^ 2)
      (fun a b _ _ _ _ => a + b) (1, 2, 3, 0) (2, 0, 1, 4) := by
  rintro ⟨-, -, h⟩
  exact absurd h (by decide)

theorem bg4Graph_adj_example :
    (bg4Graph (fun a b : ZMod 5 => a * b) (fun a b _ _ => a * b ^ 2)
      (fun a b _ _ _ _ => a + b)).Adj (Sum.inl (1, 2, 3, 0)) (Sum.inr (2, 0, 1, 3)) :=
  (bg4Graph_adj_inl_inr _ _).mpr bg4Incident_example

theorem bg4Graph_not_adj_example :
    ¬ (bg4Graph (fun a b : ZMod 5 => a * b) (fun a b _ _ => a * b ^ 2)
      (fun a b _ _ _ _ => a + b)).Adj (Sum.inl (1, 2, 3, 0)) (Sum.inr (2, 0, 1, 4)) :=
  fun h => not_bg4Incident_example ((bg4Graph_adj_inl_inr _ _).mp h)

/-- Two points are never adjacent. -/
theorem bg4Graph_not_adj_points :
    ¬ (bg4Graph (fun a b : ZMod 5 => a * b) (fun a b _ _ => a * b ^ 2)
      (fun a b _ _ _ _ => a + b)).Adj (Sum.inl (1, 2, 3, 0)) (Sum.inl (2, 0, 1, 3)) :=
  bg4Graph_not_adj_inl_inl _ _

/-- In `BΓ₄(F₅; p₁l₁, p₁l₁², p₁l₁)`, `(1, 2, 3, 0)` lies on `[2, 0, 1, 2]`. -/
theorem quadrangleLift_adj_example :
    (quadrangleLift 5 fun a b => a * b).Adj (Sum.inl (1, 2, 3, 0)) (Sum.inr (2, 0, 1, 2)) :=
  (bg4Graph_adj_inl_inr _ _).mpr ⟨by decide, by decide, by decide⟩

theorem quadrangleLift_not_adj_example :
    ¬ (quadrangleLift 5 fun a b => a * b).Adj (Sum.inl (1, 2, 3, 0)) (Sum.inr (2, 0, 1, 3)) := by
  intro h
  obtain ⟨-, -, e⟩ := (bg4Graph_adj_inl_inr _ _).mp h
  exact absurd e (by decide)

theorem quadrangleLift_zero_contains_C8 :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift 5 fun _ _ => 0) :=
  quadrangleLift_five_contains_C8 _

/-- In `BΓ₄(F₅; p₁l₁, p₁l₂, p₁l₁)`, `(1, 2, 3, 0)` lies on `[2, 0, 2, 2]`. -/
theorem biaffineQuadrangleLift_adj_example :
    (biaffineQuadrangleLift 5 fun a b => a * b).Adj (Sum.inl (1, 2, 3, 0))
      (Sum.inr (2, 0, 2, 2)) :=
  (bg4Graph_adj_inl_inr _ _).mpr ⟨by decide, by decide, by decide⟩

/-- `(1, 2, 3, 0)` is not on `[2, 0, 1, 2]` in the lift of the biaffine part of `W(5)` (the third equation
`p₃ + l₃ = p₁l₂` fails), although it is in `quadrangleLift` with the same `g`. -/
theorem biaffineQuadrangleLift_not_adj_example :
    ¬ (biaffineQuadrangleLift 5 fun a b => a * b).Adj (Sum.inl (1, 2, 3, 0))
      (Sum.inr (2, 0, 1, 2)) := by
  intro h
  obtain ⟨-, e, -⟩ := (bg4Graph_adj_inl_inr _ _).mp h
  exact absurd e (by decide)

theorem biaffineQuadrangleLift_zero_contains_C8 :
    (SimpleGraph.cycleGraph 8).IsContained (biaffineQuadrangleLift 5 fun _ _ => 0) :=
  biaffineQuadrangleLift_five_contains_C8 _

/-- `x ↦ x²` is planar over `F₅`. -/
theorem isPlanar_sq_five : IsPlanar fun x : ZMod 5 => x ^ 2 := by
  unfold IsPlanar Function.Bijective Function.Injective Function.Surjective
  decide +kernel

/-- The identity is not planar: its differences are constant. -/
theorem not_isPlanar_id_five : ¬ IsPlanar fun x : ZMod 5 => x := by
  unfold IsPlanar Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem isQuadraticFunction_example : IsQuadraticFunction fun x : ZMod 5 => 2 * x ^ 2 + 1 :=
  ⟨2, 0, 1, by decide, fun x => by beta_reduce; ring⟩

/-- An affine function is not quadratic (the leading coefficient must be nonzero). -/
theorem not_isQuadraticFunction_affine : ¬ IsQuadraticFunction fun x : ZMod 5 => 2 * x + 1 := by
  unfold IsQuadraticFunction
  decide +kernel

theorem planarFunctionsQuadratic_five_test : PlanarFunctionsQuadratic 5 :=
  planarFunctionsQuadratic_five

/-- Over the zero ring every function is planar (there is no `s ≠ 0`) but none is quadratic
(there is no `α ≠ 0`), so the property fails for `p = 1`. -/
theorem not_planarFunctionsQuadratic_one : ¬ PlanarFunctionsQuadratic 1 := by
  intro h
  have hz : ∀ s : ZMod 1, s = 0 := by decide
  obtain ⟨α, -, -, hα, -⟩ := h (fun x => x) (fun s hs => absurd (hz s) hs)
  exact hα (hz α)

/-- In the `q = 13` witness graph, `(2, 1, 0, 3)` lies on `[6, 4, 8, 7]`. The first line
coordinate `6` gives class `2`, where `u13 2 = 9` and `v13 2 = 4`. -/
theorem witness13_adj_example :
    (bg4Graph (fun p₁ l₁ : ZMod 13 => p₁ * u13 (zmodClass 13 5 (by decide) l₁))
      (fun p₁ l₁ _ _ => p₁ * v13 (zmodClass 13 5 (by decide) l₁))
      (fun p₁ l₁ _ _ _ _ => p₁ ^ 2 * u13 (zmodClass 13 5 (by decide) l₁))).Adj
      (Sum.inl (2, 1, 0, 3)) (Sum.inr (6, 4, 8, 7)) :=
  (bg4Graph_adj_inl_inr _ _).mpr ⟨by decide, by decide, by decide⟩

/-- In the `q = 13` witness graph, `(2, 1, 0, 3)` is not on `[6, 4, 8, 8]` (fourth equation fails). -/
theorem witness13_not_adj_example :
    ¬ (bg4Graph (fun p₁ l₁ : ZMod 13 => p₁ * u13 (zmodClass 13 5 (by decide) l₁))
      (fun p₁ l₁ _ _ => p₁ * v13 (zmodClass 13 5 (by decide) l₁))
      (fun p₁ l₁ _ _ _ _ => p₁ ^ 2 * u13 (zmodClass 13 5 (by decide) l₁))).Adj
      (Sum.inl (2, 1, 0, 3)) (Sum.inr (6, 4, 8, 8)) := by
  intro h
  obtain ⟨-, -, e⟩ := (bg4Graph_adj_inl_inr _ _).mp h
  exact absurd e (by decide)

/-- The closed walk `(0, 1, 2, 1)` on lines `(0, 1, 0, 1)` has zero holonomy for `p₁l₁`
over `F₅`. -/
theorem hol4_example : hol4 (fun a b : ZMod 5 => a * b) 0 1 2 1 0 1 0 1 = 0 := by
  decide

/-- The closed walk `(0, 1, 2, 3)` on lines `(0, 1, 2, 0)` has nonzero holonomy for `p₁l₁`
over `F₅`. -/
theorem hol4_ne_example : hol4 (fun a b : ZMod 5 => a * b) 0 1 2 3 0 1 2 0 ≠ 0 := by
  decide

/-- Point diagonal displacement for `p₁l₁` over `F₅`: `(1·1 - 0·1) + (2·2 - 1·2) = 3`. -/
theorem dP_example : dP (fun a b : ZMod 5 => a * b) 0 1 2 1 2 = 3 := by
  decide

/-- Point diagonal displacement `dP` is nonzero on this walk over `F₅`. -/
theorem dP_ne_example : dP (fun a b : ZMod 5 => a * b) 0 1 2 1 2 ≠ 0 := by
  decide

/-- Line diagonal displacement for `p₁l₁` over `F₅`: `(1·1 - 1·0) + (2·2 - 2·1) = 3`. -/
theorem dL_example : dL (fun a b : ZMod 5 => a * b) 1 2 0 1 2 = 3 := by
  decide

/-- Line diagonal displacement `dL` is nonzero on this walk over `F₅`. -/
theorem dL_ne_example : dL (fun a b : ZMod 5 => a * b) 1 2 0 1 2 ≠ 0 := by
  decide

/-- In the `q = 13` witness, the triangle `(u13 0, v13 0), (u13 1, v13 1), (u13 2, v13 2)`
has `det3 = 4`. -/
theorem det3_example : det3 u13 v13 0 1 2 = 4 := by
  decide

/-- Those three points of the `q = 13` witness are not collinear (`det3 ≠ 0`). -/
theorem det3_ne_example : det3 u13 v13 0 1 2 ≠ 0 := by
  decide

/-- In the `q = 13` witness, the four-class quadratic form `q4Form` evaluates to `11` on
`(0, 1, 2, 3)`. -/
theorem q4Form_example : q4Form u13 v13 0 1 2 3 = 11 := by
  decide

/-- In the `q = 13` witness, `q4Form u13 v13 0 1 2 3 ≠ 0`. -/
theorem q4Form_ne_example : q4Form u13 v13 0 1 2 3 ≠ 0 := by
  decide

/-! ### Hypothesis-satisfiability witnesses -/

theorem quadrangleLift_contains_C8_of_not_planar_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ g : ZMod p → ZMod p → ZMod p, ∃ b : ZMod p, ∃ b' : ZMod p,
      ∃ _ : b ≠ b', ∃ _ : ¬ IsPlanar fun a => g a b - g a b', True := by
  refine ⟨5, Nat.prime_five, fun _ _ => 0, 0, 1, by decide, ?_, trivial⟩
  unfold IsPlanar Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem quadrangleLift_contains_C8_of_quadratic_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 5 ≤ p, ∃ g : ZMod p → ZMod p → ZMod p,
      ∃ _ : ∀ b b' : ZMod p, b ≠ b' → IsQuadraticFunction fun a => g a b - g a b', True :=
  ⟨5, Nat.prime_five, le_rfl, fun a b => a ^ 2 * b,
    fun b b' hbb => ⟨b - b', 0, 0, sub_ne_zero.mpr hbb, fun x => by beta_reduce; ring⟩, trivial⟩

theorem quadrangleLift_contains_C8_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 5 ≤ p, ∃ _ : PlanarFunctionsQuadratic p,
      ∃ _ : ZMod p → ZMod p → ZMod p, True :=
  ⟨5, Nat.prime_five, le_rfl, planarFunctionsQuadratic_five, fun _ _ => 0, trivial⟩

theorem quadrangleLift_contains_C8_nonvacuous_cited :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 5 ≤ p, ∃ _ : ZMod p → ZMod p → ZMod p, True :=
  ⟨5, Nat.prime_five, le_rfl, fun _ _ => 0, trivial⟩

theorem biaffineQuadrangleLift_iso_nonvacuous :
    ∃ p : ℕ, ∃ _ : ZMod p → ZMod p → ZMod p, True :=
  ⟨5, fun _ _ => 0, trivial⟩

theorem biaffineQuadrangleLift_contains_C8_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 5 ≤ p, ∃ _ : PlanarFunctionsQuadratic p,
      ∃ _ : ZMod p → ZMod p → ZMod p, True :=
  ⟨5, Nat.prime_five, le_rfl, planarFunctionsQuadratic_five, fun _ _ => 0, trivial⟩

theorem biaffineQuadrangleLift_contains_C8_nonvacuous_cited :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 5 ≤ p, ∃ _ : ZMod p → ZMod p → ZMod p, True :=
  ⟨5, Nat.prime_five, le_rfl, fun _ _ => 0, trivial⟩

theorem planarFunctionsQuadratic_five_nonvacuous :
    ∃ f : ZMod 5 → ZMod 5, ∃ _ : IsPlanar f, True :=
  ⟨fun x => x ^ 2, isPlanar_sq_five, trivial⟩

theorem quadrangleLift_five_contains_C8_nonvacuous :
    ∃ _ : ZMod 5 → ZMod 5 → ZMod 5, True :=
  ⟨fun _ _ => 0, trivial⟩

theorem biaffineQuadrangleLift_five_contains_C8_nonvacuous :
    ∃ _ : ZMod 5 → ZMod 5 → ZMod 5, True :=
  ⟨fun _ _ => 0, trivial⟩

theorem c8_of_closed_walk_sep_nonvacuous :
    ∃ F : Type, ∃ _ : CommRing F, ∃ G₂ : F → F → F, ∃ G₃ : F → F → F, ∃ G₄ : F → F → F,
      ∃ a₀ : F, ∃ a₁ : F, ∃ a₂ : F, ∃ a₃ : F, ∃ b₀ : F, ∃ b₁ : F, ∃ b₂ : F, ∃ b₃ : F,
      ∃ _ : hol4 G₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0,
      ∃ _ : hol4 G₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0,
      ∃ _ : hol4 G₄ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0,
      ∃ _ : a₀ ≠ a₁, ∃ _ : a₁ ≠ a₂, ∃ _ : a₂ ≠ a₃, ∃ _ : a₃ ≠ a₀,
      ∃ _ : b₀ ≠ b₁, ∃ _ : b₁ ≠ b₂, ∃ _ : b₂ ≠ b₃, ∃ _ : b₃ ≠ b₀,
      ∃ _ : a₀ ≠ a₂ ∨ dP G₂ a₀ a₁ a₂ b₀ b₁ ≠ 0 ∨ dP G₃ a₀ a₁ a₂ b₀ b₁ ≠ 0 ∨
        dP G₄ a₀ a₁ a₂ b₀ b₁ ≠ 0,
      ∃ _ : a₁ ≠ a₃ ∨ dP G₂ a₁ a₂ a₃ b₁ b₂ ≠ 0 ∨ dP G₃ a₁ a₂ a₃ b₁ b₂ ≠ 0 ∨
        dP G₄ a₁ a₂ a₃ b₁ b₂ ≠ 0,
      ∃ _ : b₀ ≠ b₂ ∨ dL G₂ a₁ a₂ b₀ b₁ b₂ ≠ 0 ∨ dL G₃ a₁ a₂ b₀ b₁ b₂ ≠ 0 ∨
        dL G₄ a₁ a₂ b₀ b₁ b₂ ≠ 0,
      ∃ _ : b₁ ≠ b₃ ∨ dL G₂ a₂ a₃ b₁ b₂ b₃ ≠ 0 ∨ dL G₃ a₂ a₃ b₁ b₂ b₃ ≠ 0 ∨
        dL G₄ a₂ a₃ b₁ b₂ b₃ ≠ 0, True := by
  refine ⟨ZMod 5, inferInstance, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    0, 1, 2, 3, 0, 1, 2, 3,
    ?_, ?_, ?_,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    Or.inl (by decide : (0 : ZMod 5) ≠ 2), Or.inl (by decide : (1 : ZMod 5) ≠ 3),
    Or.inl (by decide : (0 : ZMod 5) ≠ 2), Or.inl (by decide : (1 : ZMod 5) ≠ 3), trivial⟩
  · simp [hol4]
  · simp [hol4]
  · simp [hol4]

/-- The field with four elements has characteristic `2`. -/
theorem plOnly_contains_C8_of_ringChar_two_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : ringChar F = 2,
      ∃ _ : 4 ≤ Fintype.card F, ∃ _ : F → F → F, ∃ _ : F → F → F, ∃ _ : F → F → F, True := by
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  refine ⟨GaloisField 2 2, inferInstance, inferInstance,
    ringChar.eq (R := GaloisField 2 2) 2, ?_, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    trivial⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 2) (by norm_num)]
  norm_num

theorem wengerType_contains_C8_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : 4 ≤ Fintype.card F,
      ∃ _ : F → F, ∃ _ : F → F, ∃ _ : F → F, True := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, ?_, fun _ => 0, fun _ => 0, fun _ => 0,
    trivial⟩
  rw [ZMod.card]
  norm_num

theorem twinBlowup_not_contains_C8_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ m : ℕ, ∃ _ : (2 : F) ≠ 0,
      ∃ c : F → Fin m, ∃ pos : F → Fin 3,
      ∃ _ : ∀ b b' : F, c b = c b' → pos b = pos b' → b = b',
      ∃ u : Fin m → F, ∃ v : Fin m → F,
      ∃ _ : ∀ i j : Fin m, i < j → u i ≠ u j,
      ∃ _ : ∀ i j k : Fin m, i < j → j < k → det3 u v i j k ≠ 0,
      ∃ _ : ∀ a b c d : Fin m, a < b → b < c → c < d →
        q4Form u v a b c d ≠ 0 ∧ q4Form u v a b d c ≠ 0 ∧ q4Form u v a c b d ≠ 0, True := by
  have h2 : (2 : ZMod 13) ≠ 0 := by decide
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact ⟨ZMod 13, inferInstance, 5, h2,
    zmodClass 13 5 (by decide), zmodPos 13, zmodClass_pos_inj 13 5 (by decide),
    u13, v13, u13_inj, det3_13, q4Form_13, trivial⟩

theorem exists_c8_free_plOnly_25_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : Fintype.card F = 25, True :=
  ⟨F25, inferInstance, inferInstance, F25.card_eq, trivial⟩

theorem exists_c8_free_plOnly_27_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : Fintype.card F = 27, True :=
  ⟨F27, inferInstance, inferInstance, F27.card_eq, trivial⟩

theorem planarFunctionsQuadratic_all_odd_prime_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 3 ≤ p, ∃ f : ZMod p → ZMod p, ∃ _ : IsPlanar f, True :=
  ⟨5, Nat.prime_five, by decide, fun x => x ^ 2, isPlanar_sq_five, trivial⟩

theorem quadrangleLift_contains_C8_unconditional_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 5 ≤ p, ∃ _ : ZMod p → ZMod p → ZMod p, True :=
  ⟨5, Nat.prime_five, le_rfl, fun _ _ => 0, trivial⟩

theorem biaffineQuadrangleLift_contains_C8_unconditional_nonvacuous :
    ∃ p : ℕ, ∃ _ : p.Prime, ∃ _ : 5 ≤ p, ∃ _ : ZMod p → ZMod p → ZMod p, True :=
  ⟨5, Nat.prime_five, le_rfl, fun _ _ => 0, trivial⟩

end GeneralizedQuadrangleC8Lift.Sanity
