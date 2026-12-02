/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.Cycle

/-!
# Twin blow-up criterion for `C₈`-free `(p₁, l₁)`-only `BΓ₄` graphs

Let `F` be a field of characteristic not `2`, let `c : F → Fin m` be a class map whose fibres
have size at most `3` (witnessed by a slot map `pos : F → Fin 3` making `b ↦ (c b, pos b)`
injective), and let `T = {(u i, v i) : i ∈ Fin m} ⊂ F²` satisfy:

1. the first coordinates `u i` are pairwise distinct;
2. no three points `(u i, v i)` are collinear (`det3 u v i j k ≠ 0`);
3. for every four distinct points in every cyclic order, the quadratic form `q4Form u v` on
   the one-dimensional kernel of `[1; u; v]` is nonzero.

Then `BΓ₄(F; p₁ · u(c l₁), p₁ · v(c l₁), p₁² · u(c l₁))` contains no `8`-cycle
(`twinBlowup_not_contains_C8`). We also provide `bg4Graph_iso_of_addEquiv` to transport
`C₈`-freeness across isomorphic finite fields.

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

open SimpleGraph

/-! ### Unpacking an `8`-cycle in `BΓ₄` and additive transport -/

/-- Any copy of `C₈` in `bg4Graph f₂ f₃ f₄` yields four distinct points and four distinct
lines, alternately incident. -/
theorem bg4_points_lines_of_c8 {F : Type*} [Add F] {f₂ : F → F → F}
    {f₃ : F → F → F → F → F} {f₄ : F → F → F → F → F → F → F}
    (h : (SimpleGraph.cycleGraph 8).IsContained (bg4Graph f₂ f₃ f₄)) :
    ∃ P₀ P₁ P₂ P₃ L₀ L₁ L₂ L₃ : F × F × F × F,
      P₀ ≠ P₁ ∧ P₀ ≠ P₂ ∧ P₀ ≠ P₃ ∧ P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
      L₀ ≠ L₁ ∧ L₀ ≠ L₂ ∧ L₀ ≠ L₃ ∧ L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ ∧
      bg4Incident f₂ f₃ f₄ P₀ L₀ ∧ bg4Incident f₂ f₃ f₄ P₁ L₀ ∧
      bg4Incident f₂ f₃ f₄ P₁ L₁ ∧ bg4Incident f₂ f₃ f₄ P₂ L₁ ∧
      bg4Incident f₂ f₃ f₄ P₂ L₂ ∧ bg4Incident f₂ f₃ f₄ P₃ L₂ ∧
      bg4Incident f₂ f₃ f₄ P₃ L₃ ∧ bg4Incident f₂ f₃ f₄ P₀ L₃ := by
  obtain ⟨c⟩ := h
  have hcyc : ∀ k : Fin 8, (SimpleGraph.cycleGraph 8).Adj k (k + 1) := by decide
  have hadj : ∀ k : Fin 8, (bg4Graph f₂ f₃ f₄).Adj (c k) (c (k + 1)) :=
    fun k => c.toHom.map_adj (hcyc k)
  have hstep_r : ∀ {P x}, (bg4Graph f₂ f₃ f₄).Adj (Sum.inl P) x →
      ∃ L, x = Sum.inr L ∧ bg4Incident f₂ f₃ f₄ P L := by
    intro P x hx
    cases x with
    | inl P' => exact absurd hx (bg4Graph_not_adj_inl_inl P P')
    | inr L => exact ⟨L, rfl, (bg4Graph_adj_inl_inr P L).mp hx⟩
  have hstep_l : ∀ {L x}, (bg4Graph f₂ f₃ f₄).Adj (Sum.inr L) x →
      ∃ P, x = Sum.inl P ∧ bg4Incident f₂ f₃ f₄ P L := by
    intro L x hx
    cases x with
    | inl P => exact ⟨P, rfl, (bg4Graph_adj_inr_inl P L).mp hx⟩
    | inr L' => exact absurd hx (bg4Graph_not_adj_inr_inr L L')
  have hv_ex : ∃ v : Fin 8 → (F × F × F × F) ⊕ (F × F × F × F),
      (∃ P₀, v 0 = Sum.inl P₀) ∧ Function.Injective v ∧
        ∀ k : Fin 8, (bg4Graph f₂ f₃ f₄).Adj (v k) (v (k + 1)) := by
    cases h0 : c 0 with
    | inl P₀ => exact ⟨c, ⟨P₀, h0⟩, c.injective, hadj⟩
    | inr L₃ =>
      obtain ⟨P₀, h1, -⟩ := hstep_l (by rw [← h0]; exact hadj 0)
      refine ⟨fun k => c (k + 1), ⟨P₀, h1⟩, ?_, fun k => hadj (k + 1)⟩
      intro a b hab
      have hshift : ∀ x y : Fin 8, x + 1 = y + 1 → x = y := by decide
      exact hshift a b (c.injective hab)
  obtain ⟨v, ⟨P₀, e0⟩, hvinj, hvadj⟩ := hv_ex
  obtain ⟨L₀, e1, i00⟩ := hstep_r (show (bg4Graph f₂ f₃ f₄).Adj (Sum.inl P₀) (v 1) by
    have h := hvadj 0; rw [e0, show (0 : Fin 8) + 1 = 1 by decide] at h; exact h)
  obtain ⟨P₁, e2, i10⟩ := hstep_l (show (bg4Graph f₂ f₃ f₄).Adj (Sum.inr L₀) (v 2) by
    have h := hvadj 1; rw [e1, show (1 : Fin 8) + 1 = 2 by decide] at h; exact h)
  obtain ⟨L₁, e3, i11⟩ := hstep_r (show (bg4Graph f₂ f₃ f₄).Adj (Sum.inl P₁) (v 3) by
    have h := hvadj 2; rw [e2, show (2 : Fin 8) + 1 = 3 by decide] at h; exact h)
  obtain ⟨P₂, e4, i21⟩ := hstep_l (show (bg4Graph f₂ f₃ f₄).Adj (Sum.inr L₁) (v 4) by
    have h := hvadj 3; rw [e3, show (3 : Fin 8) + 1 = 4 by decide] at h; exact h)
  obtain ⟨L₂, e5, i22⟩ := hstep_r (show (bg4Graph f₂ f₃ f₄).Adj (Sum.inl P₂) (v 5) by
    have h := hvadj 4; rw [e4, show (4 : Fin 8) + 1 = 5 by decide] at h; exact h)
  obtain ⟨P₃, e6, i32⟩ := hstep_l (show (bg4Graph f₂ f₃ f₄).Adj (Sum.inr L₂) (v 6) by
    have h := hvadj 5; rw [e5, show (5 : Fin 8) + 1 = 6 by decide] at h; exact h)
  obtain ⟨L₃, e7, i33⟩ := hstep_r (show (bg4Graph f₂ f₃ f₄).Adj (Sum.inl P₃) (v 7) by
    have h := hvadj 6; rw [e6, show (6 : Fin 8) + 1 = 7 by decide] at h; exact h)
  have i03 : bg4Incident f₂ f₃ f₄ P₀ L₃ := by
    have h7 := hvadj 7
    rw [e7, show (7 : Fin 8) + 1 = 0 by decide, e0] at h7
    exact (bg4Graph_adj_inr_inl P₀ L₃).mp h7
  refine ⟨P₀, P₁, P₂, P₃, L₀, L₁, L₂, L₃,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    i00, i10, i11, i21, i22, i32, i33, i03⟩
  · exact fun e => (by decide : (0 : Fin 8) ≠ 2) (hvinj (by rw [e0, e2, e]))
  · exact fun e => (by decide : (0 : Fin 8) ≠ 4) (hvinj (by rw [e0, e4, e]))
  · exact fun e => (by decide : (0 : Fin 8) ≠ 6) (hvinj (by rw [e0, e6, e]))
  · exact fun e => (by decide : (2 : Fin 8) ≠ 4) (hvinj (by rw [e2, e4, e]))
  · exact fun e => (by decide : (2 : Fin 8) ≠ 6) (hvinj (by rw [e2, e6, e]))
  · exact fun e => (by decide : (4 : Fin 8) ≠ 6) (hvinj (by rw [e4, e6, e]))
  · exact fun e => (by decide : (1 : Fin 8) ≠ 3) (hvinj (by rw [e1, e3, e]))
  · exact fun e => (by decide : (1 : Fin 8) ≠ 5) (hvinj (by rw [e1, e5, e]))
  · exact fun e => (by decide : (1 : Fin 8) ≠ 7) (hvinj (by rw [e1, e7, e]))
  · exact fun e => (by decide : (3 : Fin 8) ≠ 5) (hvinj (by rw [e3, e5, e]))
  · exact fun e => (by decide : (3 : Fin 8) ≠ 7) (hvinj (by rw [e3, e7, e]))
  · exact fun e => (by decide : (5 : Fin 8) ≠ 7) (hvinj (by rw [e5, e7, e]))

/-- Vertex bijection induced by an additive equivalence `e : F ≃+ K`. -/
def bg4AddEquiv {F K : Type*} [Add F] [Add K] (e : F ≃+ K) :
    ((F × F × F × F) ⊕ (F × F × F × F)) ≃ ((K × K × K × K) ⊕ (K × K × K × K)) where
  toFun
    | Sum.inl P => Sum.inl (e P.1, e P.2.1, e P.2.2.1, e P.2.2.2)
    | Sum.inr L => Sum.inr (e L.1, e L.2.1, e L.2.2.1, e L.2.2.2)
  invFun
    | Sum.inl P => Sum.inl (e.symm P.1, e.symm P.2.1, e.symm P.2.2.1, e.symm P.2.2.2)
    | Sum.inr L => Sum.inr (e.symm L.1, e.symm L.2.1, e.symm L.2.2.1, e.symm L.2.2.2)
  left_inv := by
    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> simp
  right_inv := by
    rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) <;> simp

/-- An additive equivalence `e : F ≃+ K` induces an isomorphism of `(p₁, l₁)`-only `BΓ₄`
graphs. -/
theorem bg4Graph_iso_of_addEquiv {F K : Type*} [Add F] [Add K] (e : F ≃+ K)
    (f₂ f₃ f₄ : F → F → F) :
    Nonempty (SimpleGraph.Iso
      (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁))
      (bg4Graph (fun a b => e (f₂ (e.symm a) (e.symm b)))
        (fun a b _ _ => e (f₃ (e.symm a) (e.symm b)))
        (fun a b _ _ _ _ => e (f₄ (e.symm a) (e.symm b))))) := by
  refine ⟨⟨bg4AddEquiv e, ?_⟩⟩
  rintro (⟨a, x₂, x₃, x₄⟩ | ⟨b, y₂, y₃, y₄⟩) (⟨a', x₂', x₃', x₄'⟩ | ⟨b', y₂', y₃', y₄'⟩)
  · simp only [bg4AddEquiv, Equiv.coe_fn_mk]
    exact iff_of_false (bg4Graph_not_adj_inl_inl _ _) (bg4Graph_not_adj_inl_inl _ _)
  · simp only [bg4AddEquiv, Equiv.coe_fn_mk, bg4Graph_adj_inl_inr, bg4Incident,
      ← e.map_add, e.symm_apply_apply, e.injective.eq_iff, iff_self]
  · simp only [bg4AddEquiv, Equiv.coe_fn_mk, bg4Graph_adj_inr_inl, bg4Incident,
      ← e.map_add, e.symm_apply_apply, e.injective.eq_iff, iff_self]
  · simp only [bg4AddEquiv, Equiv.coe_fn_mk]
    exact iff_of_false (bg4Graph_not_adj_inr_inr _ _) (bg4Graph_not_adj_inr_inr _ _)

/-! ### Determinants and the four-class quadratic form -/

theorem det3_swap12 {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F) (i j k : Fin m) :
    det3 u v i k j = -det3 u v i j k := by
  unfold det3; ring

theorem det3_rot {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F) (i j k : Fin m) :
    det3 u v j k i = det3 u v i j k := by
  unfold det3; ring

/-- Non-collinearity on strictly increasing triples extends to all pairwise distinct triples. -/
theorem det3_ne_zero_of_distinct {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F)
    (hdet : ∀ i j k : Fin m, i < j → j < k → det3 u v i j k ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det3 u v i j k ≠ 0 := by
  have hmin : ∀ a b c : Fin m, a < b → a < c → b ≠ c → det3 u v a b c ≠ 0 := by
    intro a b c hab hac hbc
    rcases lt_or_gt_of_ne hbc with h | h
    · exact hdet a b c hab h
    · rw [← neg_ne_zero, ← det3_swap12]
      exact hdet a c b hac h
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · exact hmin i j k hij' hik' hjk
    · rw [← det3_rot, ← det3_rot]
      exact hmin k i j hki' (lt_trans hki' hij') hij
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · rw [← det3_rot]
      exact hmin j k i hjk' hji' hik.symm
    · rw [← det3_rot, ← det3_rot]
      exact hmin k i j (lt_trans hkj' hji') hkj' hij

theorem q4Form_rot {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F) (i₀ i₁ i₂ i₃ : Fin m) :
    q4Form u v i₁ i₂ i₃ i₀ = q4Form u v i₀ i₁ i₂ i₃ := by
  simp only [q4Form, det3]; ring

theorem q4Form_rev {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F) (i₀ i₁ i₂ i₃ : Fin m) :
    q4Form u v i₀ i₃ i₂ i₁ = -q4Form u v i₀ i₁ i₂ i₃ := by
  simp only [q4Form, det3]; ring

/-- Nonvanishing of `q4Form` on the three cyclic orders of every strictly increasing
quadruple extends to all ordered quadruples of pairwise distinct indices. -/
theorem q4Form_ne_zero_of_distinct {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F)
    (hQ : ∀ a b c d : Fin m, a < b → b < c → c < d →
      q4Form u v a b c d ≠ 0 ∧ q4Form u v a b d c ≠ 0 ∧ q4Form u v a c b d ≠ 0)
    {i₀ i₁ i₂ i₃ : Fin m}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    q4Form u v i₀ i₁ i₂ i₃ ≠ 0 := by
  have hmin_lt : ∀ a b c d : Fin m, a < b → a < c → a < d → b < d → b ≠ c → c ≠ d →
      q4Form u v a b c d ≠ 0 := by
    intro a b c d hab hac had hbd hbc hcd
    rcases lt_or_gt_of_ne hbc with hbc' | hcb'
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · exact (hQ a b c d hab hbc' hcd').1
      · exact (hQ a b d c hab hbd hdc').2.1
    · exact (hQ a c b d hac hcb' hbd).2.2
  have hmin : ∀ a b c d : Fin m, a < b → a < c → a < d → b ≠ c → b ≠ d → c ≠ d →
      q4Form u v a b c d ≠ 0 := by
    intro a b c d hab hac had hbc hbd hcd
    rcases lt_or_gt_of_ne hbd with hbd' | hdb'
    · exact hmin_lt a b c d hab hac had hbd' hbc hcd
    · rw [← neg_ne_zero, ← q4Form_rev]
      exact hmin_lt a d c b had hac hab hdb' hcd.symm hbc.symm
  rcases lt_or_gt_of_ne h01 with h01' | h10'
  · rcases lt_or_gt_of_ne h02 with h02' | h20'
    · rcases lt_or_gt_of_ne h03 with h03' | h30'
      · exact hmin i₀ i₁ i₂ i₃ h01' h02' h03' h12 h13 h23
      · rw [← q4Form_rot, ← q4Form_rot, ← q4Form_rot]
        exact hmin i₃ i₀ i₁ i₂ h30' (lt_trans h30' h01') (lt_trans h30' h02') h01 h02 h12
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · rw [← q4Form_rot, ← q4Form_rot]
        exact hmin i₂ i₃ i₀ i₁ h23' h20' (lt_trans h20' h01') h03.symm h13.symm h01
      · rw [← q4Form_rot, ← q4Form_rot, ← q4Form_rot]
        exact hmin i₃ i₀ i₁ i₂ (lt_trans h32' h20') (lt_trans (lt_trans h32' h20') h01') h32'
          h01 h02 h12
  · rcases lt_or_gt_of_ne h12 with h12' | h21'
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · rw [← q4Form_rot]
        exact hmin i₁ i₂ i₃ i₀ h12' h13' h10' h23 h02.symm h03.symm
      · rw [← q4Form_rot, ← q4Form_rot, ← q4Form_rot]
        exact hmin i₃ i₀ i₁ i₂ (lt_trans h31' h10') h31' (lt_trans h31' h12') h01 h02 h12
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · rw [← q4Form_rot, ← q4Form_rot]
        exact hmin i₂ i₃ i₀ i₁ h23' (lt_trans h21' h10') h21' h03.symm h13.symm h01
      · rw [← q4Form_rot, ← q4Form_rot, ← q4Form_rot]
        exact hmin i₃ i₀ i₁ i₂ (lt_trans (lt_trans h32' h21') h10') (lt_trans h32' h21') h32'
          h01 h02 h12

/-! ### Twin blow-up `C₈`-freeness -/

section Blowup

variable {F : Type*} [Field F] {m : ℕ}

private theorem point_eq_of_incident_eq_fst {c : F → Fin m} {u v : Fin m → F}
    {P Q L : F × F × F × F}
    (hP : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P L)
    (hQ : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) Q L)
    (ha : P.1 = Q.1) : P = Q := by
  rcases P with ⟨a, p₂, p₃, p₄⟩
  rcases Q with ⟨a', q₂, q₃, q₄⟩
  rcases L with ⟨b, l₂, l₃, l₄⟩
  dsimp at ha
  subst ha
  rcases hP with ⟨hp₂, hp₃, hp₄⟩
  rcases hQ with ⟨hq₂, hq₃, hq₄⟩
  dsimp at hp₂ hp₃ hp₄ hq₂ hq₃ hq₄
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · linear_combination hp₂ - hq₂
  · linear_combination hp₃ - hq₃
  · linear_combination hp₄ - hq₄

private theorem line_snd_eq_of_incident_eq_class {c : F → Fin m} {u v : Fin m → F}
    {P L L' : F × F × F × F}
    (hL : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P L)
    (hL' : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P L')
    (hc : c L.1 = c L'.1) : L.2 = L'.2 := by
  rcases P with ⟨a, p₂, p₃, p₄⟩
  rcases L with ⟨b, l₂, l₃, l₄⟩
  rcases L' with ⟨b', l₂', l₃', l₄'⟩
  dsimp at hc
  rcases hL with ⟨hl₂, hl₃, hl₄⟩
  rcases hL' with ⟨hl₂', hl₃', hl₄'⟩
  dsimp at hl₂ hl₃ hl₄ hl₂' hl₃' hl₄' ⊢
  rw [hc] at hl₂ hl₃ hl₄
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination hl₂ - hl₂'
  · linear_combination hl₃ - hl₃'
  · linear_combination hl₄ - hl₄'

private theorem point_eq_of_incident_eq_class_snd {c : F → Fin m} {u v : Fin m → F}
    {P Q L L' : F × F × F × F}
    (hP : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P L)
    (hQ : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) Q L')
    (hc : c L.1 = c L'.1) (hs : L.2 = L'.2) (ha : P.1 = Q.1) : P = Q := by
  rcases P with ⟨a, p₂, p₃, p₄⟩
  rcases Q with ⟨a', q₂, q₃, q₄⟩
  rcases L with ⟨b, l₂, l₃, l₄⟩
  rcases L' with ⟨b', l₂', l₃', l₄'⟩
  dsimp at hc hs ha
  subst ha
  rcases hP with ⟨hp₂, hp₃, hp₄⟩
  rcases hQ with ⟨hq₂, hq₃, hq₄⟩
  dsimp at hp₂ hp₃ hp₄ hq₂ hq₃ hq₄
  have h2 : l₂ = l₂' := congrArg Prod.fst hs
  have h3 : l₃ = l₃' := congrArg (fun t => t.2.1) hs
  have h4 : l₄ = l₄' := congrArg (fun t => t.2.2) hs
  rw [hc, h2] at hp₂
  rw [hc, h3] at hp₃
  rw [hc, h4] at hp₄
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · linear_combination hp₂ - hq₂
  · linear_combination hp₃ - hq₃
  · linear_combination hp₄ - hq₄

private theorem no_two_class_sum {u : Fin m → F}
    (hu : ∀ i j : Fin m, i < j → u i ≠ u j)
    {j₀ j₁ : Fin m} (h01 : j₀ ≠ j₁) (s₀ s₁ : F)
    (hsum : s₀ + s₁ = 0) (hu_sum : s₀ * u j₀ + s₁ * u j₁ = 0) : s₀ = 0 := by
  have hu_ne : u j₀ - u j₁ ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne h01 with h | h
    · exact hu j₀ j₁ h
    · exact (hu j₁ j₀ h).symm
  have hprod : s₀ * (u j₀ - u j₁) = 0 := by linear_combination hu_sum - u j₁ * hsum
  exact (mul_eq_zero.mp hprod).resolve_right hu_ne

private theorem no_collinear_walk {u v : Fin m → F}
    (hdet : ∀ i j k : Fin m, i < j → j < k → det3 u v i j k ≠ 0)
    {j₀ j₁ j₂ : Fin m} (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂)
    (s₀ s₁ s₂ : F) (hsum : s₀ + s₁ + s₂ = 0)
    (hu_sum : s₀ * u j₀ + s₁ * u j₁ + s₂ * u j₂ = 0)
    (hv_sum : s₀ * v j₀ + s₁ * v j₁ + s₂ * v j₂ = 0) : s₁ = 0 := by
  have hprod : s₁ * det3 u v j₀ j₁ j₂ = 0 := by
    unfold det3
    linear_combination (v j₂ - v j₀) * (hu_sum - u j₀ * hsum) -
      (u j₂ - u j₀) * (hv_sum - v j₀ * hsum)
  exact (mul_eq_zero.mp hprod).resolve_right (det3_ne_zero_of_distinct u v hdet h01 h02 h12)

private theorem no_adj_eq {c : F → Fin m} {pos : F → Fin 3} {u v : Fin m → F}
    (hfib : ∀ b b' : F, c b = c b' → pos b = pos b' → b = b')
    (hu : ∀ i j : Fin m, i < j → u i ≠ u j)
    (hdet : ∀ i j k : Fin m, i < j → j < k → det3 u v i j k ≠ 0)
    {P₀ P₁ P₂ P₃ L₀ L₁ L₂ L₃ : F × F × F × F}
    (hP₀₂ : P₀ ≠ P₂) (hP₂₃ : P₂ ≠ P₃) (hP₃₀ : P₃ ≠ P₀)
    (hL₀₁ : L₀ ≠ L₁) (hL₀₂ : L₀ ≠ L₂) (hL₀₃ : L₀ ≠ L₃)
    (hL₁₂ : L₁ ≠ L₂) (hL₁₃ : L₁ ≠ L₃) (hL₂₃ : L₂ ≠ L₃)
    (i00 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₀ L₀)
    (i10 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₁ L₀)
    (i11 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₁ L₁)
    (i21 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₂ L₁)
    (i22 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₂ L₂)
    (i32 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₃ L₂)
    (i33 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₃ L₃)
    (i03 : bg4Incident (fun a b => a * u (c b)) (fun a b _ _ => a * v (c b))
      (fun a b _ _ _ _ => a ^ 2 * u (c b)) P₀ L₃)
    (hc01 : c L₀.1 = c L₁.1) : False := by
  have hs01 : L₀.2 = L₁.2 := line_snd_eq_of_incident_eq_class i10 i11 hc01
  have hD : P₂.1 - P₀.1 ≠ 0 := fun h =>
    hP₀₂ (point_eq_of_incident_eq_class_snd i00 i21 hc01 hs01 (by linear_combination -h))
  have hd₂ : P₃.1 - P₂.1 ≠ 0 := fun h =>
    hP₂₃ (point_eq_of_incident_eq_fst i22 i32 (by linear_combination -h))
  have hd₃ : P₀.1 - P₃.1 ≠ 0 := fun h =>
    hP₃₀ (point_eq_of_incident_eq_fst i33 i03 (by linear_combination -h))
  have h00 := i00; have h10 := i10; have h11 := i11; have h21 := i21
  have h22 := i22; have h32 := i32; have h33 := i33; have h03 := i03
  dsimp only [bg4Incident] at h00 h10 h11 h21 h22 h32 h33 h03
  have hu_hol : (P₂.1 - P₀.1) * u (c L₀.1) + (P₃.1 - P₂.1) * u (c L₂.1) +
      (P₀.1 - P₃.1) * u (c L₃.1) = 0 := by
    have hraw : (P₁.1 - P₀.1) * u (c L₀.1) + (P₂.1 - P₁.1) * u (c L₁.1) +
        (P₃.1 - P₂.1) * u (c L₂.1) + (P₀.1 - P₃.1) * u (c L₃.1) = 0 := by
      linear_combination -(h10.1 - h00.1 + h21.1 - h11.1 + h32.1 - h22.1 + h03.1 - h33.1)
    rw [← hc01] at hraw
    linear_combination hraw
  have hv_hol : (P₂.1 - P₀.1) * v (c L₀.1) + (P₃.1 - P₂.1) * v (c L₂.1) +
      (P₀.1 - P₃.1) * v (c L₃.1) = 0 := by
    have hraw : (P₁.1 - P₀.1) * v (c L₀.1) + (P₂.1 - P₁.1) * v (c L₁.1) +
        (P₃.1 - P₂.1) * v (c L₂.1) + (P₀.1 - P₃.1) * v (c L₃.1) = 0 := by
      linear_combination -(h10.2.1 - h00.2.1 + h21.2.1 - h11.2.1 +
        h32.2.1 - h22.2.1 + h03.2.1 - h33.2.1)
    rw [← hc01] at hraw
    linear_combination hraw
  by_cases hc23 : c L₂.1 = c L₃.1
  · by_cases hc02 : c L₀.1 = c L₂.1
    · have hc12 : c L₁.1 = c L₂.1 := hc01.symm.trans hc02
      have hs12 : L₁.2 = L₂.2 := line_snd_eq_of_incident_eq_class i21 i22 hc12
      have hs23 : L₂.2 = L₃.2 := line_snd_eq_of_incident_eq_class i32 i33 hc23
      have hb01 : L₀.1 ≠ L₁.1 := fun e => hL₀₁ (Prod.ext e hs01)
      have hb02 : L₀.1 ≠ L₂.1 := fun e => hL₀₂ (Prod.ext e (hs01.trans hs12))
      have hb03 : L₀.1 ≠ L₃.1 := fun e => hL₀₃ (Prod.ext e ((hs01.trans hs12).trans hs23))
      have hb12 : L₁.1 ≠ L₂.1 := fun e => hL₁₂ (Prod.ext e hs12)
      have hb13 : L₁.1 ≠ L₃.1 := fun e => hL₁₃ (Prod.ext e (hs12.trans hs23))
      have hb23 : L₂.1 ≠ L₃.1 := fun e => hL₂₃ (Prod.ext e hs23)
      have h0 := (pos L₀.1).isLt
      have h1 := (pos L₁.1).isLt
      have h2 := (pos L₂.1).isLt
      have h3 := (pos L₃.1).isLt
      have hpair : (pos L₀.1).val = (pos L₁.1).val ∨ (pos L₀.1).val = (pos L₂.1).val ∨
          (pos L₀.1).val = (pos L₃.1).val ∨ (pos L₁.1).val = (pos L₂.1).val ∨
          (pos L₁.1).val = (pos L₃.1).val ∨ (pos L₂.1).val = (pos L₃.1).val := by omega
      rcases hpair with h | h | h | h | h | h
      · exact hb01 (hfib L₀.1 L₁.1 hc01 (Fin.ext h))
      · exact hb02 (hfib L₀.1 L₂.1 hc02 (Fin.ext h))
      · exact hb03 (hfib L₀.1 L₃.1 (hc02.trans hc23) (Fin.ext h))
      · exact hb12 (hfib L₁.1 L₂.1 hc12 (Fin.ext h))
      · exact hb13 (hfib L₁.1 L₃.1 (hc12.trans hc23) (Fin.ext h))
      · exact hb23 (hfib L₂.1 L₃.1 hc23 (Fin.ext h))
    · rw [← hc23] at hu_hol
      exact hD (no_two_class_sum hu hc02 (P₂.1 - P₀.1) ((P₃.1 - P₂.1) + (P₀.1 - P₃.1))
        (by ring) (by linear_combination hu_hol))
  · by_cases hc02 : c L₀.1 = c L₂.1
    · have hc03 : c L₀.1 ≠ c L₃.1 := fun h => hc23 (hc02.symm.trans h)
      rw [← hc02] at hu_hol
      exact hd₃ (no_two_class_sum hu hc03.symm (P₀.1 - P₃.1) ((P₂.1 - P₀.1) + (P₃.1 - P₂.1))
        (by ring) (by linear_combination hu_hol))
    · by_cases hc03 : c L₀.1 = c L₃.1
      · rw [← hc03] at hu_hol
        exact hd₂ (no_two_class_sum hu (Ne.symm hc02) (P₃.1 - P₂.1) ((P₂.1 - P₀.1) + (P₀.1 - P₃.1))
          (by ring) (by linear_combination hu_hol))
      · exact hd₂ (no_collinear_walk hdet hc02 hc03 hc23
          (P₂.1 - P₀.1) (P₃.1 - P₂.1) (P₀.1 - P₃.1) (by ring) hu_hol hv_hol)

private theorem q4_kernel_vanish {u v : Fin m → F} {i₀ i₁ i₂ i₃ : Fin m} {d₀ d₁ d₂ d₃ : F}
    (h1 : d₀ + d₁ + d₂ + d₃ = 0)
    (hu : d₀ * u i₀ + d₁ * u i₁ + d₂ * u i₂ + d₃ * u i₃ = 0)
    (hv : d₀ * v i₀ + d₁ * v i₁ + d₂ * v i₂ + d₃ * v i₃ = 0)
    (hQd : d₀ ^ 2 * (u i₀ - u i₁) + (d₀ + d₁) ^ 2 * (u i₁ - u i₂) + d₃ ^ 2 * (u i₂ - u i₃) = 0) :
    d₀ ^ 2 * q4Form u v i₀ i₁ i₂ i₃ = 0 := by
  have he1 : det3 u v i₁ i₂ i₃ * d₁ + det3 u v i₀ i₂ i₃ * d₀ = 0 := by
    unfold det3
    linear_combination (u i₂ * v i₃ - u i₃ * v i₂) * h1 + (v i₂ - v i₃) * hu + (u i₃ - u i₂) * hv
  have he3 : det3 u v i₁ i₂ i₃ * d₃ + det3 u v i₀ i₁ i₂ * d₀ = 0 := by
    unfold det3
    linear_combination (u i₁ * v i₂ - u i₂ * v i₁) * h1 + (v i₁ - v i₂) * hu + (u i₂ - u i₁) * hv
  unfold q4Form
  dsimp only
  linear_combination (det3 u v i₁ i₂ i₃) ^ 2 * hQd -
    (u i₁ - u i₂) * (2 * det3 u v i₁ i₂ i₃ * d₀ + det3 u v i₁ i₂ i₃ * d₁ -
      det3 u v i₀ i₂ i₃ * d₀) * he1 -
    (u i₂ - u i₃) * (det3 u v i₁ i₂ i₃ * d₃ - det3 u v i₀ i₁ i₂ * d₀) * he3

end Blowup

/-- General twin blow-up `C₈`-freeness theorem: if `char(F) ≠ 2`, `c : F → Fin m` has fibres
of size at most `3`, `u` is injective, no three points `(u i, v i)` are collinear, and the
four-class quadratic form `q4Form u v` never vanishes on distinct quadruples, then
`BΓ₄(F; p₁ · u(c l₁), p₁ · v(c l₁), p₁² · u(c l₁))` contains no `8`-cycle. -/
theorem twinBlowup_not_contains_C8 {F : Type*} [Field F] {m : ℕ}
    (h2 : (2 : F) ≠ 0) (c : F → Fin m) (pos : F → Fin 3)
    (hfib : ∀ b b' : F, c b = c b' → pos b = pos b' → b = b')
    (u v : Fin m → F)
    (hu : ∀ i j : Fin m, i < j → u i ≠ u j)
    (hdet : ∀ i j k : Fin m, i < j → j < k → det3 u v i j k ≠ 0)
    (hQ : ∀ a b c d : Fin m, a < b → b < c → c < d →
      q4Form u v a b c d ≠ 0 ∧ q4Form u v a b d c ≠ 0 ∧ q4Form u v a c b d ≠ 0) :
    ¬ (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => p₁ * u (c l₁)) (fun p₁ l₁ _ _ => p₁ * v (c l₁))
        (fun p₁ l₁ _ _ _ _ => p₁ ^ 2 * u (c l₁))) := by
  intro hc8
  obtain ⟨P₀, P₁, P₂, P₃, L₀, L₁, L₂, L₃,
    hP₀₁, hP₀₂, hP₀₃, hP₁₂, hP₁₃, hP₂₃,
    hL₀₁, hL₀₂, hL₀₃, hL₁₂, hL₁₃, hL₂₃,
    i00, i10, i11, i21, i22, i32, i33, i03⟩ := bg4_points_lines_of_c8 hc8
  by_cases hc01 : c L₀.1 = c L₁.1
  · exact no_adj_eq hfib hu hdet hP₀₂ hP₂₃ hP₀₃.symm
      hL₀₁ hL₀₂ hL₀₃ hL₁₂ hL₁₃ hL₂₃ i00 i10 i11 i21 i22 i32 i33 i03 hc01
  by_cases hc12 : c L₁.1 = c L₂.1
  · exact no_adj_eq hfib hu hdet hP₁₃ hP₀₃.symm hP₀₁
      hL₁₂ hL₁₃ hL₀₁.symm hL₂₃ hL₀₂.symm hL₀₃.symm i11 i21 i22 i32 i33 i03 i00 i10 hc12
  by_cases hc23 : c L₂.1 = c L₃.1
  · exact no_adj_eq hfib hu hdet hP₀₂.symm hP₀₁ hP₁₂
      hL₂₃ hL₀₂.symm hL₁₂.symm hL₀₃.symm hL₁₃.symm hL₀₁ i22 i32 i33 i03 i00 i10 i11 i21 hc23
  by_cases hc30 : c L₃.1 = c L₀.1
  · exact no_adj_eq hfib hu hdet hP₁₃.symm hP₁₂ hP₂₃
      hL₀₃.symm hL₁₃.symm hL₂₃.symm hL₀₁ hL₀₂ hL₁₂ i33 i03 i00 i10 i11 i21 i22 i32 hc30
  have hd₀ : P₁.1 - P₀.1 ≠ 0 := fun h =>
    hP₀₁ (point_eq_of_incident_eq_fst i00 i10 (by linear_combination -h))
  have hd₁ : P₂.1 - P₁.1 ≠ 0 := fun h =>
    hP₁₂ (point_eq_of_incident_eq_fst i11 i21 (by linear_combination -h))
  have h00 := i00; have h10 := i10; have h11 := i11; have h21 := i21
  have h22 := i22; have h32 := i32; have h33 := i33; have h03 := i03
  dsimp only [bg4Incident] at h00 h10 h11 h21 h22 h32 h33 h03
  have hu_hol : (P₁.1 - P₀.1) * u (c L₀.1) + (P₂.1 - P₁.1) * u (c L₁.1) +
      (P₃.1 - P₂.1) * u (c L₂.1) + (P₀.1 - P₃.1) * u (c L₃.1) = 0 := by
    linear_combination -(h10.1 - h00.1 + h21.1 - h11.1 + h32.1 - h22.1 + h03.1 - h33.1)
  have hv_hol : (P₁.1 - P₀.1) * v (c L₀.1) + (P₂.1 - P₁.1) * v (c L₁.1) +
      (P₃.1 - P₂.1) * v (c L₂.1) + (P₀.1 - P₃.1) * v (c L₃.1) = 0 := by
    linear_combination -(h10.2.1 - h00.2.1 + h21.2.1 - h11.2.1 +
      h32.2.1 - h22.2.1 + h03.2.1 - h33.2.1)
  have hq_hol : (P₁.1 ^ 2 - P₀.1 ^ 2) * u (c L₀.1) + (P₂.1 ^ 2 - P₁.1 ^ 2) * u (c L₁.1) +
      (P₃.1 ^ 2 - P₂.1 ^ 2) * u (c L₂.1) + (P₀.1 ^ 2 - P₃.1 ^ 2) * u (c L₃.1) = 0 := by
    linear_combination -(h10.2.2 - h00.2.2 + h21.2.2 - h11.2.2 +
      h32.2.2 - h22.2.2 + h03.2.2 - h33.2.2)
  by_cases hc02 : c L₀.1 = c L₂.1
  · by_cases hc13 : c L₁.1 = c L₃.1
    · rw [← hc02, ← hc13] at hu_hol hq_hol
      have he02 : (P₁.1 - P₀.1) + (P₃.1 - P₂.1) = 0 :=
        no_two_class_sum hu hc01 ((P₁.1 - P₀.1) + (P₃.1 - P₂.1))
          ((P₂.1 - P₁.1) + (P₀.1 - P₃.1)) (by ring) (by linear_combination hu_hol)
      have he13 : (P₂.1 - P₁.1) + (P₀.1 - P₃.1) = 0 := by linear_combination -he02
      have hprod : 2 * (P₁.1 - P₀.1) * (P₂.1 - P₁.1) * (u (c L₁.1) - u (c L₀.1)) = 0 := by
        linear_combination hq_hol -
          ((P₃.1 + P₂.1) * he02 + (P₁.1 - P₀.1) * he13) * u (c L₀.1) -
          ((P₀.1 + P₃.1) * he13 - (P₂.1 - P₁.1) * he02) * u (c L₁.1)
      have hu_ne : u (c L₁.1) - u (c L₀.1) ≠ 0 := by
        apply sub_ne_zero.mpr
        rcases lt_or_gt_of_ne hc01 with h | h
        · exact (hu _ _ h).symm
        · exact hu _ _ h
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hd₀) hd₁) hu_ne hprod
    · rw [← hc02] at hu_hol hv_hol
      exact hd₁ (no_collinear_walk hdet hc01 (Ne.symm hc30) hc13
        ((P₁.1 - P₀.1) + (P₃.1 - P₂.1)) (P₂.1 - P₁.1) (P₀.1 - P₃.1) (by ring)
        (by linear_combination hu_hol) (by linear_combination hv_hol))
  · by_cases hc13 : c L₁.1 = c L₃.1
    · rw [← hc13] at hu_hol hv_hol
      exact hd₀ (no_collinear_walk hdet (Ne.symm hc01) hc12 hc02
        ((P₂.1 - P₁.1) + (P₀.1 - P₃.1)) (P₁.1 - P₀.1) (P₃.1 - P₂.1) (by ring)
        (by linear_combination hu_hol) (by linear_combination hv_hol))
    · -- All four classes are pairwise distinct
      have hQd : (P₁.1 - P₀.1) ^ 2 * (u (c L₀.1) - u (c L₁.1)) +
          ((P₁.1 - P₀.1) + (P₂.1 - P₁.1)) ^ 2 * (u (c L₁.1) - u (c L₂.1)) +
          (P₀.1 - P₃.1) ^ 2 * (u (c L₂.1) - u (c L₃.1)) = 0 := by
        linear_combination hq_hol - 2 * P₀.1 * hu_hol
      have hQw : (P₁.1 - P₀.1) ^ 2 * q4Form u v (c L₀.1) (c L₁.1) (c L₂.1) (c L₃.1) = 0 :=
        q4_kernel_vanish (by ring) hu_hol hv_hol hQd
      have hQne : q4Form u v (c L₀.1) (c L₁.1) (c L₂.1) (c L₃.1) ≠ 0 :=
        q4Form_ne_zero_of_distinct u v hQ hc01 hc02 (Ne.symm hc30) hc12 hc13 hc23
      exact mul_ne_zero (pow_ne_zero 2 hd₀) hQne hQw

end GeneralizedQuadrangleC8Lift
