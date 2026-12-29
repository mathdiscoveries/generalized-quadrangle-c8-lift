/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.Cycle

/-!
# Structured `(p₁, l₁)`-only `BΓ₄` classes that always contain `C₈`

For `BΓ₄(F; f₂, f₃, f₄)` whose three functions depend on `p₁, l₁` only:

* Over a commutative ring, `c8_of_closed_walk_sep` gives an `8`-cycle if all three holonomies
  vanish, `aᵢ ≠ aᵢ₊₁` and `bᵢ ≠ bᵢ₊₁` hold cyclically for the point and line first coordinates,
  and each diagonal pair differs in its first coordinate or one of the three lifted coordinates.
* `plOnly_contains_C8_of_ringChar_two`: over a finite field of characteristic `2` with at
  least four elements the graph always contains an `8`-cycle. If some column difference
  `x ↦ f(x, b) - f(x, b')` takes two values at `a, a'`, the walk `a, a', a, a'` on the lines
  `b, b', b, b'` closes, since its holonomy is twice a difference; otherwise every column
  difference is constant and every closed walk closes (`c8_of_constant_columns`).
* `wengerType_contains_C8` (generalized Wenger graphs `fᵢ = gᵢ(p₁) l₁`): over every finite
  field with at least four elements the graph contains an `8`-cycle; the walk `a, a', a, a'`
  on the lines `0, 1, 0, -1` closes in every field.

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

open SimpleGraph

/-- A closed walk with vanishing holonomy in all three coordinates lifts to an `8`-cycle of
the `(p₁, l₁)`-only `BΓ₄` graph, provided consecutive point and line first coordinates differ
and the two diagonal pairs of points and of lines are separated by their first coordinates or
by any of the three other coordinates. -/
theorem c8_of_closed_walk_sep {F : Type*} [CommRing F] (G₂ G₃ G₄ : F → F → F)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F)
    (h₂ : hol4 G₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0) (h₃ : hol4 G₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0)
    (h₄ : hol4 G₄ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0)
    (ha₀₁ : a₀ ≠ a₁) (ha₁₂ : a₁ ≠ a₂) (ha₂₃ : a₂ ≠ a₃) (ha₃₀ : a₃ ≠ a₀)
    (hb₀₁ : b₀ ≠ b₁) (hb₁₂ : b₁ ≠ b₂) (hb₂₃ : b₂ ≠ b₃) (hb₃₀ : b₃ ≠ b₀)
    (hP₀₂ : a₀ ≠ a₂ ∨ dP G₂ a₀ a₁ a₂ b₀ b₁ ≠ 0 ∨ dP G₃ a₀ a₁ a₂ b₀ b₁ ≠ 0 ∨
      dP G₄ a₀ a₁ a₂ b₀ b₁ ≠ 0)
    (hP₁₃ : a₁ ≠ a₃ ∨ dP G₂ a₁ a₂ a₃ b₁ b₂ ≠ 0 ∨ dP G₃ a₁ a₂ a₃ b₁ b₂ ≠ 0 ∨
      dP G₄ a₁ a₂ a₃ b₁ b₂ ≠ 0)
    (hL₀₂ : b₀ ≠ b₂ ∨ dL G₂ a₁ a₂ b₀ b₁ b₂ ≠ 0 ∨ dL G₃ a₁ a₂ b₀ b₁ b₂ ≠ 0 ∨
      dL G₄ a₁ a₂ b₀ b₁ b₂ ≠ 0)
    (hL₁₃ : b₁ ≠ b₃ ∨ dL G₂ a₂ a₃ b₁ b₂ b₃ ≠ 0 ∨ dL G₃ a₂ a₃ b₁ b₂ b₃ ≠ 0 ∨
      dL G₄ a₂ a₃ b₁ b₂ b₃ ≠ 0) :
    (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => G₂ p₁ l₁) (fun p₁ l₁ _ _ => G₃ p₁ l₁)
        (fun p₁ l₁ _ _ _ _ => G₄ p₁ l₁)) := by
  simp only [hol4] at h₂ h₃ h₄
  refine bg4_c8_of_points_lines
    (a₀, 0, 0, 0)
    (a₁, G₂ a₁ b₀ - G₂ a₀ b₀, G₃ a₁ b₀ - G₃ a₀ b₀, G₄ a₁ b₀ - G₄ a₀ b₀)
    (a₂, G₂ a₂ b₁ - G₂ a₁ b₁ + G₂ a₁ b₀ - G₂ a₀ b₀, G₃ a₂ b₁ - G₃ a₁ b₁ + G₃ a₁ b₀ - G₃ a₀ b₀,
      G₄ a₂ b₁ - G₄ a₁ b₁ + G₄ a₁ b₀ - G₄ a₀ b₀)
    (a₃, G₂ a₃ b₂ - G₂ a₂ b₂ + G₂ a₂ b₁ - G₂ a₁ b₁ + G₂ a₁ b₀ - G₂ a₀ b₀,
      G₃ a₃ b₂ - G₃ a₂ b₂ + G₃ a₂ b₁ - G₃ a₁ b₁ + G₃ a₁ b₀ - G₃ a₀ b₀,
      G₄ a₃ b₂ - G₄ a₂ b₂ + G₄ a₂ b₁ - G₄ a₁ b₁ + G₄ a₁ b₀ - G₄ a₀ b₀)
    (b₀, G₂ a₀ b₀, G₃ a₀ b₀, G₄ a₀ b₀)
    (b₁, G₂ a₁ b₁ - G₂ a₁ b₀ + G₂ a₀ b₀, G₃ a₁ b₁ - G₃ a₁ b₀ + G₃ a₀ b₀,
      G₄ a₁ b₁ - G₄ a₁ b₀ + G₄ a₀ b₀)
    (b₂, G₂ a₂ b₂ - G₂ a₂ b₁ + G₂ a₁ b₁ - G₂ a₁ b₀ + G₂ a₀ b₀,
      G₃ a₂ b₂ - G₃ a₂ b₁ + G₃ a₁ b₁ - G₃ a₁ b₀ + G₃ a₀ b₀,
      G₄ a₂ b₂ - G₄ a₂ b₁ + G₄ a₁ b₁ - G₄ a₁ b₀ + G₄ a₀ b₀)
    (b₃, G₂ a₃ b₃ - G₂ a₃ b₂ + G₂ a₂ b₂ - G₂ a₂ b₁ + G₂ a₁ b₁ - G₂ a₁ b₀ + G₂ a₀ b₀,
      G₃ a₃ b₃ - G₃ a₃ b₂ + G₃ a₂ b₂ - G₃ a₂ b₁ + G₃ a₁ b₁ - G₃ a₁ b₀ + G₃ a₀ b₀,
      G₄ a₃ b₃ - G₄ a₃ b₂ + G₄ a₂ b₂ - G₄ a₂ b₁ + G₄ a₁ b₁ - G₄ a₁ b₀ + G₄ a₀ b₀)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (incident_pl (by ring) (by ring) (by ring)) (incident_pl (by ring) (by ring) (by ring))
    (incident_pl (by ring) (by ring) (by ring)) (incident_pl (by ring) (by ring) (by ring))
    (incident_pl (by ring) (by ring) (by ring)) (incident_pl (by ring) (by ring) (by ring))
    (incident_pl (by ring) (by ring) (by ring))
    (incident_pl (by linear_combination -h₂) (by linear_combination -h₃)
      (by linear_combination -h₄))
  -- points
  · exact fun e => ha₀₁ (congrArg Prod.fst e)
  · intro e
    simp only [Prod.mk.injEq] at e
    rcases hP₀₂ with h | h | h | h
    · exact h e.1
    · exact h (by unfold dP; linear_combination -e.2.1)
    · exact h (by unfold dP; linear_combination -e.2.2.1)
    · exact h (by unfold dP; linear_combination -e.2.2.2)
  · exact fun e => ha₃₀ (congrArg Prod.fst e).symm
  · exact fun e => ha₁₂ (congrArg Prod.fst e)
  · intro e
    simp only [Prod.mk.injEq] at e
    rcases hP₁₃ with h | h | h | h
    · exact h e.1
    · exact h (by unfold dP; linear_combination -e.2.1)
    · exact h (by unfold dP; linear_combination -e.2.2.1)
    · exact h (by unfold dP; linear_combination -e.2.2.2)
  · exact fun e => ha₂₃ (congrArg Prod.fst e)
  -- lines
  · exact fun e => hb₀₁ (congrArg Prod.fst e)
  · intro e
    simp only [Prod.mk.injEq] at e
    rcases hL₀₂ with h | h | h | h
    · exact h e.1
    · exact h (by unfold dL; linear_combination -e.2.1)
    · exact h (by unfold dL; linear_combination -e.2.2.1)
    · exact h (by unfold dL; linear_combination -e.2.2.2)
  · exact fun e => hb₃₀ (congrArg Prod.fst e).symm
  · exact fun e => hb₁₂ (congrArg Prod.fst e)
  · intro e
    simp only [Prod.mk.injEq] at e
    rcases hL₁₃ with h | h | h | h
    · exact h e.1
    · exact h (by unfold dL; linear_combination -e.2.1)
    · exact h (by unfold dL; linear_combination -e.2.2.1)
    · exact h (by unfold dL; linear_combination -e.2.2.2)
  · exact fun e => hb₂₃ (congrArg Prod.fst e)

section Walk

variable {F : Type*} [CommRing F]

/-- If every column difference `x ↦ G(x, b) - G(x, b')` of all three functions is constant,
the walk through four distinct points and four distinct lines with the same first
coordinates `e₀, e₁, e₂, e₃` closes and lifts to an `8`-cycle. -/
theorem c8_of_constant_columns (G₂ G₃ G₄ : F → F → F)
    (hc₂ : ∀ x x' b b' : F, G₂ x b - G₂ x b' = G₂ x' b - G₂ x' b')
    (hc₃ : ∀ x x' b b' : F, G₃ x b - G₃ x b' = G₃ x' b - G₃ x' b')
    (hc₄ : ∀ x x' b b' : F, G₄ x b - G₄ x b' = G₄ x' b - G₄ x' b')
    (e₀ e₁ e₂ e₃ : F) (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃) (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => G₂ p₁ l₁) (fun p₁ l₁ _ _ => G₃ p₁ l₁)
        (fun p₁ l₁ _ _ _ _ => G₄ p₁ l₁)) := by
  have hol : ∀ G : F → F → F, (∀ x x' b b' : F, G x b - G x b' = G x' b - G x' b') →
      hol4 G e₀ e₁ e₂ e₃ e₀ e₁ e₂ e₃ = 0 := by
    intro G hc
    simp only [hol4]
    linear_combination hc e₁ e₀ e₀ e₀ + hc e₂ e₁ e₁ e₀ + hc e₃ e₂ e₂ e₀ + hc e₀ e₃ e₃ e₀
  exact c8_of_closed_walk G₂ G₃ G₄ e₀ e₁ e₂ e₃ e₀ e₁ e₂ e₃ (hol G₂ hc₂) (hol G₃ hc₃)
    (hol G₄ hc₄) h01 h12 h23 h03.symm h01 h12 h23 h03.symm (Or.inl h02) (Or.inl h13)
    (Or.inl h02) (Or.inl h13)

/-- A column difference taking distinct values at `a, a'` separates all four diagonal pairs
of the walk `a, a', a, a'` on the lines `b, b', b, b'`. -/
theorem sep_of_column_ne (G : F → F → F) {a a' b b' : F}
    (h : G a b - G a b' ≠ G a' b - G a' b') :
    dP G a a' a b b' ≠ 0 ∧ dP G a' a a' b' b ≠ 0 ∧ dL G a' a b b' b ≠ 0 ∧
      dL G a a' b' b b' ≠ 0 := by
  refine ⟨fun hd => h ?_, fun hd => h ?_, fun hd => h ?_, fun hd => h ?_⟩
  · unfold dP at hd; linear_combination -hd
  · unfold dP at hd; linear_combination -hd
  · unfold dL at hd; linear_combination hd
  · unfold dL at hd; linear_combination hd

/-- In characteristic `2` (`2 = 0`), with four distinct elements, every `BΓ₄` whose three
functions depend on `p₁, l₁` only contains an `8`-cycle. -/
theorem plOnly_contains_C8_of_two_eq_zero (h2 : (2 : F) = 0) (e₀ e₁ e₂ e₃ : F)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (h23 : e₂ ≠ e₃) (f₂ f₃ f₄ : F → F → F) :
    (cycleGraph 8).IsContained
      (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  by_cases hk : ∃ a a' b b' : F, f₂ a b - f₂ a b' ≠ f₂ a' b - f₂ a' b' ∨
      f₃ a b - f₃ a b' ≠ f₃ a' b - f₃ a' b' ∨ f₄ a b - f₄ a b' ≠ f₄ a' b - f₄ a' b'
  · obtain ⟨a, a', b, b', hne⟩ := hk
    have haa : a ≠ a' := by
      rintro rfl
      rcases hne with h | h | h <;> exact h rfl
    have hbb : b ≠ b' := by
      rintro rfl
      rcases hne with h | h | h <;> exact h (by ring)
    have hol : ∀ G : F → F → F, hol4 G a a' a a' b b' b b' = 0 := by
      intro G
      simp only [hol4]
      linear_combination (G a' b - G a b + G a b' - G a' b') * h2
    have walk := c8_of_closed_walk_sep f₂ f₃ f₄ a a' a a' b b' b b' (hol f₂) (hol f₃) (hol f₄)
      haa haa.symm haa haa.symm hbb hbb.symm hbb hbb.symm
    rcases hne with h | h | h
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := sep_of_column_ne f₂ h
      exact walk (Or.inr (Or.inl k₁)) (Or.inr (Or.inl k₂)) (Or.inr (Or.inl k₃))
        (Or.inr (Or.inl k₄))
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := sep_of_column_ne f₃ h
      exact walk (Or.inr (Or.inr (Or.inl k₁))) (Or.inr (Or.inr (Or.inl k₂)))
        (Or.inr (Or.inr (Or.inl k₃))) (Or.inr (Or.inr (Or.inl k₄)))
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := sep_of_column_ne f₄ h
      exact walk (Or.inr (Or.inr (Or.inr k₁))) (Or.inr (Or.inr (Or.inr k₂)))
        (Or.inr (Or.inr (Or.inr k₃))) (Or.inr (Or.inr (Or.inr k₄)))
  · push Not at hk
    exact c8_of_constant_columns f₂ f₃ f₄ (fun x x' b b' => (hk x x' b b').1)
      (fun x x' b b' => (hk x x' b b').2.1) (fun x x' b b' => (hk x x' b b').2.2)
      e₀ e₁ e₂ e₃ h01 h02 h03 h12 h13 h23

end Walk

section Field

variable {F : Type*} [Field F]

/-- When `g a ≠ g a'`, all four diagonal separation tests hold for the walk
`a, a', a, a'` on the lines `0, 1, 0, -1`. The lifted coordinate `g(p₁) l₁` separates both
point pairs and the lines with first coordinate `0`. The other lines differ in their first
coordinates `1, -1` or, in characteristic `2`, in the lifted coordinate. -/
theorem linear_sep (g : F → F) {a a' : F} (h : g a ≠ g a') :
    dP (fun x l => g x * l) a a' a 0 1 ≠ 0 ∧ dP (fun x l => g x * l) a' a a' 1 0 ≠ 0 ∧
      dL (fun x l => g x * l) a' a 0 1 0 ≠ 0 ∧
      ((1 : F) ≠ -1 ∨ dL (fun x l => g x * l) a a' 1 0 (-1) ≠ 0) := by
  refine ⟨fun hd => h ?_, fun hd => h ?_, fun hd => h ?_, ?_⟩
  · unfold dP at hd; beta_reduce at hd; linear_combination hd
  · unfold dP at hd; beta_reduce at hd; linear_combination hd
  · unfold dL at hd; beta_reduce at hd; linear_combination -hd
  · by_cases h1 : (1 : F) = -1
    · right
      intro hd
      apply h
      unfold dL at hd
      beta_reduce at hd
      linear_combination -hd - g a' * h1
    · exact Or.inl h1

/-- Generalized Wenger graphs `BΓ₄(F; g₂(p₁) l₁, g₃(p₁) l₁, g₄(p₁) l₁)` over a field with
four distinct elements contain an `8`-cycle. -/
theorem wengerType_contains_C8_of_four (e₀ e₁ e₂ e₃ : F) (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂)
    (h03 : e₀ ≠ e₃) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (g₂ g₃ g₄ : F → F) :
    (cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => g₂ p₁ * l₁) (fun p₁ l₁ _ _ => g₃ p₁ * l₁)
        (fun p₁ l₁ _ _ _ _ => g₄ p₁ * l₁)) := by
  by_cases hk : ∃ a a' : F, g₂ a ≠ g₂ a' ∨ g₃ a ≠ g₃ a' ∨ g₄ a ≠ g₄ a'
  · obtain ⟨a, a', hne⟩ := hk
    have haa : a ≠ a' := by
      rintro rfl
      rcases hne with h | h | h <;> exact h rfl
    have h10 : (1 : F) ≠ 0 := one_ne_zero
    have hm : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hol : ∀ g : F → F, hol4 (fun x l => g x * l) a a' a a' 0 1 0 (-1) = 0 := by
      intro g
      simp only [hol4]
      ring
    have walk := c8_of_closed_walk_sep (fun x l => g₂ x * l) (fun x l => g₃ x * l)
      (fun x l => g₄ x * l) a a' a a' 0 1 0 (-1) (hol g₂) (hol g₃) (hol g₄)
      haa haa.symm haa haa.symm h10.symm h10 hm.symm hm
    rcases hne with h | h | h
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := linear_sep g₂ h
      exact walk (Or.inr (Or.inl k₁)) (Or.inr (Or.inl k₂)) (Or.inr (Or.inl k₃))
        (k₄.elim Or.inl fun k => Or.inr (Or.inl k))
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := linear_sep g₃ h
      exact walk (Or.inr (Or.inr (Or.inl k₁))) (Or.inr (Or.inr (Or.inl k₂)))
        (Or.inr (Or.inr (Or.inl k₃))) (k₄.elim Or.inl fun k => Or.inr (Or.inr (Or.inl k)))
    · obtain ⟨k₁, k₂, k₃, k₄⟩ := linear_sep g₄ h
      exact walk (Or.inr (Or.inr (Or.inr k₁))) (Or.inr (Or.inr (Or.inr k₂)))
        (Or.inr (Or.inr (Or.inr k₃))) (k₄.elim Or.inl fun k => Or.inr (Or.inr (Or.inr k)))
  · push Not at hk
    exact c8_of_constant_columns (fun x l => g₂ x * l) (fun x l => g₃ x * l)
      (fun x l => g₄ x * l)
      (fun x x' b b' => by rw [(hk x x').1])
      (fun x x' b b' => by rw [(hk x x').2.1])
      (fun x x' b b' => by rw [(hk x x').2.2])
      e₀ e₁ e₂ e₃ h01 h02 h03 h12 h13 h23

end Field

/-- Four distinct elements of a finite type with at least four elements. -/
theorem exists_four_distinct {F : Type*} [Fintype F] (h : 4 ≤ Fintype.card F) :
    ∃ e₀ e₁ e₂ e₃ : F, e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₀ ≠ e₃ ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 4) (β := F)
    (by simpa using h)
  exact ⟨φ 0, φ 1, φ 2, φ 3, φ.injective.ne (by decide), φ.injective.ne (by decide),
    φ.injective.ne (by decide), φ.injective.ne (by decide), φ.injective.ne (by decide),
    φ.injective.ne (by decide)⟩

/-- Characteristic-2 `(p₁, l₁)`-only `C₈`-containment: over a finite field of characteristic `2`
with at least four elements, every `BΓ₄(F; f₂(p₁, l₁), f₃(p₁, l₁), f₄(p₁, l₁))` contains an
`8`-cycle. -/
theorem plOnly_contains_C8_of_ringChar_two (F : Type) [Field F] [Fintype F]
    (hchar : ringChar F = 2) (hcard : 4 ≤ Fintype.card F) (f₂ f₃ f₄ : F → F → F) :
    (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  have h2 : (2 : F) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [hchar] at this
    exact_mod_cast this
  obtain ⟨e₀, e₁, e₂, e₃, h01, h02, h03, h12, h13, h23⟩ := exists_four_distinct hcard
  exact plOnly_contains_C8_of_two_eq_zero h2 e₀ e₁ e₂ e₃ h01 h02 h03 h12 h13 h23 f₂ f₃ f₄

/-- Generalized Wenger `C₈`-containment: over every finite field with at least four elements,
every generalized Wenger graph `BΓ₄(F; g₂(p₁) l₁, g₃(p₁) l₁, g₄(p₁) l₁)` contains an
`8`-cycle. -/
theorem wengerType_contains_C8 (F : Type) [Field F] [Fintype F] (hcard : 4 ≤ Fintype.card F)
    (g₂ g₃ g₄ : F → F) :
    (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => g₂ p₁ * l₁) (fun p₁ l₁ _ _ => g₃ p₁ * l₁)
        (fun p₁ l₁ _ _ _ _ => g₄ p₁ * l₁)) := by
  obtain ⟨e₀, e₁, e₂, e₃, h01, h02, h03, h12, h13, h23⟩ := exists_four_distinct hcard
  exact wengerType_contains_C8_of_four e₀ e₁ e₂ e₃ h01 h02 h03 h12 h13 h23 g₂ g₃ g₄

end GeneralizedQuadrangleC8Lift
