/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.Defs

/-!
# Eight-cycles in `BΓ₄` graphs

* Adjacency in `bg4Graph`: a point and a line are adjacent iff incident; two points, or two
  lines, are never adjacent.
* `cycleGraph_eight_isContained`: eight distinct vertices `v 0, …, v 7` with `v i` adjacent
  to `v (i + 1)` (indices mod `8`) give a copy of `C₈`.
* `bg4_c8_of_points_lines`: four distinct points and four distinct lines, alternately
  incident, give a copy of `C₈` in `BΓ₄`.
* `c8_of_closed_walk`: for a `BΓ₄` whose three functions depend on `p₁, l₁` only, a closed
  walk with point first coordinates `a₀, …, a₃` and line first coordinates `b₀, …, b₃`
  whose holonomy `hol4` vanishes in all three coordinates lifts to an `8`-cycle, as soon
  as the eight lifted vertices are distinct (sufficient conditions are hypotheses).

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

open SimpleGraph

section Adj

variable {F : Type*} [Add F] {f₂ : F → F → F} {f₃ : F → F → F → F → F}
  {f₄ : F → F → F → F → F → F → F}

theorem bg4Graph_adj_inl_inr (P L : F × F × F × F) :
    (bg4Graph f₂ f₃ f₄).Adj (Sum.inl P) (Sum.inr L) ↔ bg4Incident f₂ f₃ f₄ P L := by
  rw [bg4Graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨P', L', h₁, h₂, h⟩ | ⟨P', L', h₁, h₂, h⟩⟩
    · cases h₁
      cases h₂
      exact h
    · cases h₁
  · intro h
    exact ⟨Sum.inl_ne_inr, Or.inl ⟨P, L, rfl, rfl, h⟩⟩

theorem bg4Graph_adj_inr_inl (P L : F × F × F × F) :
    (bg4Graph f₂ f₃ f₄).Adj (Sum.inr L) (Sum.inl P) ↔ bg4Incident f₂ f₃ f₄ P L := by
  rw [SimpleGraph.adj_comm]
  exact bg4Graph_adj_inl_inr P L

theorem bg4Graph_not_adj_inl_inl (P P' : F × F × F × F) :
    ¬ (bg4Graph f₂ f₃ f₄).Adj (Sum.inl P) (Sum.inl P') := by
  rw [bg4Graph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩⟩ <;> cases h

theorem bg4Graph_not_adj_inr_inr (L L' : F × F × F × F) :
    ¬ (bg4Graph f₂ f₃ f₄).Adj (Sum.inr L) (Sum.inr L') := by
  rw [bg4Graph, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩⟩ <;> cases h

end Adj

/-- Eight distinct vertices, consecutive ones (indices mod `8`) adjacent, give a copy of
the cycle graph `C₈`. -/
theorem cycleGraph_eight_isContained {V : Type*} {G : SimpleGraph V} (v : Fin 8 → V)
    (hinj : Function.Injective v) (hadj : ∀ i : Fin 8, G.Adj (v i) (v (i + 1))) :
    (cycleGraph 8).IsContained G := by
  refine ⟨⟨⟨v, ?_⟩, fun a b h => hinj h⟩⟩
  intro a b hab
  have hab' : (cycleGraph (6 + 2)).Adj a b := hab
  rw [cycleGraph_adj] at hab'
  rcases hab' with h | h
  · obtain rfl : a = b + 1 := sub_eq_iff_eq_add'.mp h
    exact (hadj b).symm
  · obtain rfl : b = a + 1 := sub_eq_iff_eq_add'.mp h
    exact hadj a

/-- Four distinct points and four distinct lines of `BΓ₄`, with `Pᵢ` and `Pᵢ₊₁` on `Lᵢ`
(indices mod `4`), form an `8`-cycle. -/
theorem bg4_c8_of_points_lines {F : Type*} [Add F] {f₂ : F → F → F}
    {f₃ : F → F → F → F → F} {f₄ : F → F → F → F → F → F → F}
    (P₀ P₁ P₂ P₃ L₀ L₁ L₂ L₃ : F × F × F × F)
    (h₀₁ : P₀ ≠ P₁) (h₀₂ : P₀ ≠ P₂) (h₀₃ : P₀ ≠ P₃) (h₁₂ : P₁ ≠ P₂) (h₁₃ : P₁ ≠ P₃)
    (h₂₃ : P₂ ≠ P₃)
    (k₀₁ : L₀ ≠ L₁) (k₀₂ : L₀ ≠ L₂) (k₀₃ : L₀ ≠ L₃) (k₁₂ : L₁ ≠ L₂) (k₁₃ : L₁ ≠ L₃)
    (k₂₃ : L₂ ≠ L₃)
    (i₀₀ : bg4Incident f₂ f₃ f₄ P₀ L₀) (i₁₀ : bg4Incident f₂ f₃ f₄ P₁ L₀)
    (i₁₁ : bg4Incident f₂ f₃ f₄ P₁ L₁) (i₂₁ : bg4Incident f₂ f₃ f₄ P₂ L₁)
    (i₂₂ : bg4Incident f₂ f₃ f₄ P₂ L₂) (i₃₂ : bg4Incident f₂ f₃ f₄ P₃ L₂)
    (i₃₃ : bg4Incident f₂ f₃ f₄ P₃ L₃) (i₀₃ : bg4Incident f₂ f₃ f₄ P₀ L₃) :
    (cycleGraph 8).IsContained (bg4Graph f₂ f₃ f₄) := by
  have h₁₀ := h₀₁.symm
  have h₂₀ := h₀₂.symm
  have h₃₀ := h₀₃.symm
  have h₂₁ := h₁₂.symm
  have h₃₁ := h₁₃.symm
  have h₃₂ := h₂₃.symm
  have k₁₀ := k₀₁.symm
  have k₂₀ := k₀₂.symm
  have k₃₀ := k₀₃.symm
  have k₂₁ := k₁₂.symm
  have k₃₁ := k₁₃.symm
  have k₃₂ := k₂₃.symm
  refine cycleGraph_eight_isContained
    ![Sum.inl P₀, Sum.inr L₀, Sum.inl P₁, Sum.inr L₁, Sum.inl P₂, Sum.inr L₂, Sum.inl P₃,
      Sum.inr L₃] ?_ ?_
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i
    fin_cases i <;> simp_all [bg4Graph_adj_inl_inr, bg4Graph_adj_inr_inl]

section Walk

variable {F : Type*} [CommRing F]

/-- Incidence in a `BΓ₄` whose functions depend on `p₁, l₁` only. -/
theorem incident_pl {G₂ G₃ G₄ : F → F → F} {a b x₂ x₃ x₄ y₂ y₃ y₄ : F}
    (e₂ : x₂ + y₂ = G₂ a b) (e₃ : x₃ + y₃ = G₃ a b) (e₄ : x₄ + y₄ = G₄ a b) :
    bg4Incident (fun p₁ l₁ => G₂ p₁ l₁) (fun p₁ l₁ _ _ => G₃ p₁ l₁)
      (fun p₁ l₁ _ _ _ _ => G₄ p₁ l₁) (a, x₂, x₃, x₄) (b, y₂, y₃, y₄) :=
  ⟨e₂, e₃, e₄⟩

/-- A closed walk with vanishing holonomy in all three coordinates lifts to an `8`-cycle of
the `BΓ₄` with functions `G₂(p₁,l₁)`, `G₃(p₁,l₁)`, `G₄(p₁,l₁)`, provided consecutive point
and line first coordinates differ and the two diagonal pairs of points and of lines are
separated by their first or second coordinates. -/
theorem c8_of_closed_walk (G₂ G₃ G₄ : F → F → F) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F)
    (h₂ : hol4 G₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0) (h₃ : hol4 G₃ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0)
    (h₄ : hol4 G₄ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ = 0)
    (ha₀₁ : a₀ ≠ a₁) (ha₁₂ : a₁ ≠ a₂) (ha₂₃ : a₂ ≠ a₃) (ha₃₀ : a₃ ≠ a₀)
    (hb₀₁ : b₀ ≠ b₁) (hb₁₂ : b₁ ≠ b₂) (hb₂₃ : b₂ ≠ b₃) (hb₃₀ : b₃ ≠ b₀)
    (hP₀₂ : a₀ ≠ a₂ ∨ G₂ a₁ b₀ - G₂ a₀ b₀ + (G₂ a₂ b₁ - G₂ a₁ b₁) ≠ 0)
    (hP₁₃ : a₁ ≠ a₃ ∨ G₂ a₂ b₁ - G₂ a₁ b₁ + (G₂ a₃ b₂ - G₂ a₂ b₂) ≠ 0)
    (hL₀₂ : b₀ ≠ b₂ ∨ G₂ a₁ b₁ - G₂ a₁ b₀ + (G₂ a₂ b₂ - G₂ a₂ b₁) ≠ 0)
    (hL₁₃ : b₁ ≠ b₃ ∨ G₂ a₂ b₂ - G₂ a₂ b₁ + (G₂ a₃ b₃ - G₂ a₃ b₂) ≠ 0) :
    (cycleGraph 8).IsContained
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
  · rcases hP₀₂ with h | h
    · exact fun e => h (congrArg Prod.fst e)
    · intro e
      simp only [Prod.mk.injEq] at e
      exact h (by linear_combination -e.2.1)
  · exact fun e => ha₃₀ (congrArg Prod.fst e).symm
  · exact fun e => ha₁₂ (congrArg Prod.fst e)
  · rcases hP₁₃ with h | h
    · exact fun e => h (congrArg Prod.fst e)
    · intro e
      simp only [Prod.mk.injEq] at e
      exact h (by linear_combination -e.2.1)
  · exact fun e => ha₂₃ (congrArg Prod.fst e)
  -- lines
  · exact fun e => hb₀₁ (congrArg Prod.fst e)
  · rcases hL₀₂ with h | h
    · exact fun e => h (congrArg Prod.fst e)
    · intro e
      simp only [Prod.mk.injEq] at e
      exact h (by linear_combination -e.2.1)
  · exact fun e => hb₃₀ (congrArg Prod.fst e).symm
  · exact fun e => hb₁₂ (congrArg Prod.fst e)
  · rcases hL₁₃ with h | h
    · exact fun e => h (congrArg Prod.fst e)
    · intro e
      simp only [Prod.mk.injEq] at e
      exact h (by linear_combination -e.2.1)
  · exact fun e => hb₂₃ (congrArg Prod.fst e)

end Walk

end GeneralizedQuadrangleC8Lift
