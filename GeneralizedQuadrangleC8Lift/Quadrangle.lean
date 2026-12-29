/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.Cycle

/-!
# Prime-field quadrangle-lift obstruction: every `(p₁, l₁)`-lift of the biaffine part of `W(p)` contains an `8`-cycle

For a prime `p ≥ 5` and `g : F_p² → F_p`, `quadrangleLift p g` is
`BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))`. The proof has three steps: Steps 1 and 3 and the
application of Step 2 are formalized here, while Step 2 itself enters as the explicit
external hypothesis `PlanarFunctionsQuadratic p` for general primes (and is proved
unconditionally in Lean at `p = 5` in `PlanarFive.lean`).

* Step 1, `quadrangleLift_contains_C8_of_not_planar`: if some column difference
  `κ(a) = g(a, b) - g(a, b')`, `b ≠ b'`, is not planar, a parallelogram walk
  `a, a + s, a' + s, a'` on the lines `b, b', b, b'` closes up and lifts to an `8`-cycle.
* Step 2 is the cited planar-function theorem (`PlanarFunctionsQuadratic p`).
* Step 3, `quadrangleLift_contains_C8_of_quadratic`: if every column difference is a
  quadratic function, write `g(a, b) = g(a, 0) + A(b)a² + B(b)a + C(b)` with `A` injective
  and close a walk on the four lines `0, 1, 2, x`; the holonomy is
  `2a₀tS_A + t²R + tS_B`. In Case A, the scaled third divided difference
  `S_A = 2x(x−1)(x−2) A[0,1,2,x]` is nonzero for some `x ∉ {0, 1, 2}`, so we solve for `a₀`.
  Case B: `A` is linear; then `x = 3` with `t = S_B / (24 (A 1 - A 0))` if `S_B ≠ 0`, and
  the reordered walk on the lines `0, 1, 3, 2` (holonomy identically zero) if `S_B = 0`.

`quadrangleLift_contains_C8` combines the three steps; `biaffineQuadrangleLift_iso` gives
the isomorphism `BΓ₄(F_p; p₁l₁, p₁l₂, g) ≅ BΓ₄(F_p; p₁l₁, p₁l₁², ḡ)` with
`ḡ(x, y) = g(y, x)`, which transfers the result to the lift of the biaffine part
`BΓ₃(F_p; p₁l₁, p₁l₂)` of `W(p)`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

open SimpleGraph

/-- A natural number strictly between `0` and the prime `p` is nonzero in `ZMod p`. -/
theorem natCast_ne_zero_of_lt {p : ℕ} (hp : p.Prime) {n : ℕ} (h0 : 0 < n) (hn : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

theorem two_ne_zero_of_five_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have := natCast_ne_zero_of_lt hp (n := 2) (by norm_num) (by omega)
  exact_mod_cast this

theorem three_ne_zero_of_five_le {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  have := natCast_ne_zero_of_lt hp (n := 3) (by norm_num) (by omega)
  exact_mod_cast this

/-- The leading coefficient of a quadratic polynomial function is unique when `2 ≠ 0`. -/
theorem quad_coeff_unique {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {α β γ α' β' γ' : F}
    (h : ∀ x : F, α * x ^ 2 + β * x + γ = α' * x ^ 2 + β' * x + γ') : α = α' := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have e : (2 : F) * (α - α') = 0 := by linear_combination h1 + hm - 2 * h0
  have := (mul_eq_zero.mp e).resolve_left h2
  linear_combination this

/-! ## Step 1: parallelograms -/

/-- Step 1. If a column difference `a ↦ g(a, b) - g(a, b')` with `b ≠ b'` is not planar,
`BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an `8`-cycle. -/
theorem quadrangleLift_contains_C8_of_not_planar (p : ℕ) (hp : p.Prime)
    (g : ZMod p → ZMod p → ZMod p) (b b' : ZMod p) (hbb : b ≠ b')
    (hnp : ¬ IsPlanar fun a => g a b - g a b') :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold IsPlanar at hnp
  push Not at hnp
  obtain ⟨s, hs, hbij⟩ := hnp
  have hninj : ¬ Function.Injective
      fun x : ZMod p => (g (x + s) b - g (x + s) b') - (g x b - g x b') :=
    fun h => hbij (Finite.injective_iff_bijective.mp h)
  unfold Function.Injective at hninj
  push Not at hninj
  obtain ⟨x, y, hxy, hne⟩ := hninj
  have hbb' : b - b' ≠ 0 := sub_ne_zero.mpr hbb
  have hb'b : b' - b ≠ 0 := sub_ne_zero.mpr hbb.symm
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
  refine c8_of_closed_walk (fun a l => a * l) (fun a l => a * l ^ 2) g
    x (x + s) (y + s) y b b' b b'
    (by simp only [hol4]; ring) (by simp only [hol4]; ring)
    (by simp only [hol4]; linear_combination hxy)
    (fun h => hs (by linear_combination -h)) (fun h => hne (by linear_combination h))
    (fun h => hs (by linear_combination h)) (fun h => hne h.symm)
    hbb hbb.symm hbb hbb.symm ?_ ?_ ?_ ?_
  · by_cases h : x = y + s
    · right
      intro e
      exact mul_ne_zero hs hbb' (by linear_combination e + b' * h)
    · exact Or.inl h
  · by_cases h : x + s = y
    · right
      intro e
      exact mul_ne_zero hs hb'b (by linear_combination e + b' * h)
    · exact Or.inl h
  · right
    intro e
    exact mul_ne_zero hyx hbb' (by linear_combination e)
  · right
    intro e
    exact mul_ne_zero hs hbb' (by linear_combination e)

/-! ## Step 3: quadratic column differences -/

/-- Weights of the closed walk on the lines `0, 1, 2, x` (the kernel of the Vandermonde
matrix of `0, 1, 2, x`, scaled by `2x(x-1)(x-2)`); the fourth weight is `2`. -/
def mw₀ {F : Type*} [CommRing F] (x : F) : F := -((x - 1) * (x - 2))

/-- Second weight of the main walk. -/
def mw₁ {F : Type*} [CommRing F] (x : F) : F := 2 * x * (x - 2)

/-- Third weight of the main walk. -/
def mw₂ {F : Type*} [CommRing F] (x : F) : F := -(x * (x - 1))

/-- For an odd prime `p`, `x ∉ {0, 1, 2}` and `t ≠ 0`, the main walk on the lines
`0, 1, 2, x` starting at `a₀` with step `t` lifts to an `8`-cycle when its fourth-coordinate
holonomy vanishes. -/
theorem quadrangleLift_c8_of_main {p : ℕ} (hp : p.Prime) (g : ZMod p → ZMod p → ZMod p)
    (x a₀ t : ZMod p) (h2 : (2 : ZMod p) ≠ 0) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx2 : x ≠ 2)
    (ht : t ≠ 0)
    (hhol : hol4 g a₀ (a₀ + t * mw₀ x) (a₀ + t * mw₀ x + t * mw₁ x)
      (a₀ + t * mw₀ x + t * mw₁ x + t * mw₂ x) 0 1 2 x = 0) :
    (cycleGraph 8).IsContained (quadrangleLift p g) := by
  have := Fact.mk hp
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hx2' : x - 2 ≠ 0 := sub_ne_zero.mpr hx2
  have hw₀ : t * mw₀ x ≠ 0 := mul_ne_zero ht (neg_ne_zero.mpr (mul_ne_zero hx1' hx2'))
  have hw₁ : t * mw₁ x ≠ 0 := mul_ne_zero ht (mul_ne_zero (mul_ne_zero h2 hx0) hx2')
  have hw₂ : t * mw₂ x ≠ 0 := mul_ne_zero ht (neg_ne_zero.mpr (mul_ne_zero hx0 hx1'))
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  refine c8_of_closed_walk (fun a l => a * l) (fun a l => a * l ^ 2) g
    a₀ (a₀ + t * mw₀ x) (a₀ + t * mw₀ x + t * mw₁ x) (a₀ + t * mw₀ x + t * mw₁ x + t * mw₂ x)
    0 1 2 x
    (by simp only [hol4, mw₀, mw₁, mw₂]; ring) (by simp only [hol4, mw₀, mw₁, mw₂]; ring)
    hhol
    (fun h => hw₀ (by linear_combination -h)) (fun h => hw₁ (by linear_combination -h))
    (fun h => hw₂ (by linear_combination -h))
    (fun h => mul_ne_zero h2 ht (by simp only [mw₀, mw₁, mw₂] at h; linear_combination -h))
    (fun h => h1 (by linear_combination -h)) (fun h => h1 (by linear_combination -h))
    (fun h => hx2 h.symm) hx0
    (Or.inr fun e => hw₁ (by linear_combination e))
    (Or.inr fun e => mul_ne_zero (mul_ne_zero h2 ht) hx0
      (by simp only [mw₀, mw₁, mw₂] at e; linear_combination -e))
    (Or.inl fun h => h2 h.symm) (Or.inl fun h => hx1 h.symm)

/-- The reordered walk on the lines `0, 1, 3, 2` through the points `0, -2, 4, 6` lifts to
an `8`-cycle when its fourth-coordinate holonomy vanishes. -/
theorem quadrangleLift_c8_of_reordered {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (g : ZMod p → ZMod p → ZMod p) (hhol : hol4 g 0 (-2) 4 6 0 1 3 2 = 0) :
    (cycleGraph 8).IsContained (quadrangleLift p g) := by
  have := Fact.mk hp
  have h2 := two_ne_zero_of_five_le hp h5
  have h3 := three_ne_zero_of_five_le hp h5
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 4 by norm_num]; exact mul_ne_zero h2 h4
  refine c8_of_closed_walk (fun a l => a * l) (fun a l => a * l ^ 2) g
    0 (-2) 4 6 0 1 3 2
    (by simp only [hol4]; ring) (by simp only [hol4]; ring) hhol
    (fun h => h2 (by linear_combination h)) (fun h => h6 (by linear_combination -h))
    (fun h => h2 (by linear_combination -h)) (fun h => h6 (by linear_combination h))
    (fun h => h1 (by linear_combination -h)) (fun h => h2 (by linear_combination -h))
    (fun h => h1 (by linear_combination h)) (fun h => h2 (by linear_combination h))
    (Or.inl fun h => h4 (by linear_combination -h)) (Or.inl fun h => h8 (by linear_combination -h))
    (Or.inl fun h => h3 (by linear_combination -h)) (Or.inl fun h => h1 (by linear_combination -h))

/-- Step 3. If every column difference `a ↦ g(a, b) - g(a, b')`, `b ≠ b'`, is a quadratic
function, `BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an `8`-cycle (`p ≥ 5` prime). -/
theorem quadrangleLift_contains_C8_of_quadratic (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (g : ZMod p → ZMod p → ZMod p)
    (hq : ∀ b b' : ZMod p, b ≠ b' → IsQuadraticFunction fun a => g a b - g a b') :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) := by
  have := Fact.mk hp
  have h2 := two_ne_zero_of_five_le hp h5
  have h3 := three_ne_zero_of_five_le hp h5
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  -- the decomposition `g(a, b) = g(a, 0) + A(b)a² + B(b)a + C(b)`
  have hex : ∀ b : ZMod p, ∃ A B C : ZMod p, ∀ x, g x b - g x 0 = A * x ^ 2 + B * x + C := by
    intro b
    by_cases hb : b = 0
    · exact ⟨0, 0, 0, fun x => by rw [hb]; ring⟩
    · obtain ⟨α, β, γ, -, h⟩ := hq b 0 hb
      exact ⟨α, β, γ, h⟩
  choose A B C hABC using hex
  have hdec : ∀ b x, g x b = g x 0 + (A b * x ^ 2 + B b * x + C b) :=
    fun b x => by linear_combination hABC b x
  -- `A` is injective
  have hAinj : ∀ b b', b ≠ b' → A b ≠ A b' := by
    intro b b' hbb' hAeq
    obtain ⟨α, β, γ, hα, h⟩ := hq b b' hbb'
    have key : ∀ x, (A b - A b') * x ^ 2 + (B b - B b') * x + (C b - C b') =
        α * x ^ 2 + β * x + γ := by
      intro x
      have e := h x
      beta_reduce at e
      linear_combination e - hdec b x + hdec b' x
    have := quad_coeff_unique h2 key
    exact hα (by rw [← this, hAeq, sub_self])
  -- the holonomy in terms of `A` and `B`
  have hhol : ∀ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ZMod p, hol4 g a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ =
      A b₀ * (a₁ ^ 2 - a₀ ^ 2) + A b₁ * (a₂ ^ 2 - a₁ ^ 2) + A b₂ * (a₃ ^ 2 - a₂ ^ 2) +
        A b₃ * (a₀ ^ 2 - a₃ ^ 2) +
      (B b₀ * (a₁ - a₀) + B b₁ * (a₂ - a₁) + B b₂ * (a₃ - a₂) + B b₃ * (a₀ - a₃)) := by
    intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    simp only [hol4]
    linear_combination hdec b₀ a₁ - hdec b₀ a₀ + hdec b₁ a₂ - hdec b₁ a₁ + hdec b₂ a₃ -
      hdec b₂ a₂ + hdec b₃ a₀ - hdec b₃ a₃
  by_cases hA : ∃ x : ZMod p, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧
      mw₀ x * A 0 + mw₁ x * A 1 + mw₂ x * A 2 + 2 * A x ≠ 0
  · -- Case A: a nonzero scaled third divided difference of `A`
    obtain ⟨x, hx0, hx1, hx2, hS⟩ := hA
    obtain ⟨S, hSdef⟩ : ∃ S : ZMod p,
        S = mw₀ x * A 0 + mw₁ x * A 1 + mw₂ x * A 2 + 2 * A x := ⟨_, rfl⟩
    rw [← hSdef] at hS
    obtain ⟨R, hRdef⟩ : ∃ R : ZMod p, R = A 0 * mw₀ x ^ 2 + A 1 * mw₁ x * (2 * mw₀ x + mw₁ x) +
        A 2 * mw₂ x * (2 * mw₀ x + 2 * mw₁ x + mw₂ x) +
        A x * (-(mw₀ x + mw₁ x + mw₂ x)) * (mw₀ x + mw₁ x + mw₂ x) := ⟨_, rfl⟩
    obtain ⟨SB, hSBdef⟩ : ∃ SB : ZMod p, SB = mw₀ x * B 0 + mw₁ x * B 1 + mw₂ x * B 2 -
        (mw₀ x + mw₁ x + mw₂ x) * B x := ⟨_, rfl⟩
    have h2S : 2 * S ≠ 0 := mul_ne_zero h2 hS
    obtain ⟨a₀, key⟩ : ∃ a₀ : ZMod p, 2 * a₀ * S = -(R + SB) := by
      refine ⟨-(R + SB) * (2 * S)⁻¹, ?_⟩
      calc 2 * (-(R + SB) * (2 * S)⁻¹) * S = -(R + SB) * ((2 * S)⁻¹ * (2 * S)) := by ring
        _ = -(R + SB) := by rw [inv_mul_cancel₀ h2S, mul_one]
    have hw : mw₀ x + mw₁ x + mw₂ x = -2 := by simp only [mw₀, mw₁, mw₂]; ring
    refine quadrangleLift_c8_of_main hp g x a₀ 1 h2 hx0 hx1 hx2 h1 ?_
    rw [hhol]
    linear_combination (-2 * a₀ * A x) * hw - 2 * a₀ * hSdef - hRdef - hSBdef + key
  · -- Case B: `A` is linear
    push Not at hA
    have hquad : ∀ x : ZMod p, 2 * A x =
        (x - 1) * (x - 2) * A 0 - 2 * x * (x - 2) * A 1 + x * (x - 1) * A 2 := by
      intro x
      by_cases hx0 : x = 0
      · rw [hx0]; ring
      by_cases hx1 : x = 1
      · rw [hx1]; ring
      by_cases hx2 : x = 2
      · rw [hx2]; ring
      have := hA x hx0 hx1 hx2
      simp only [mw₀, mw₁, mw₂] at this
      linear_combination this
    have hm1 : (1 : ZMod p) ≠ -1 := by
      intro h; exact h2 (by linear_combination h)
    -- the quadratic coefficient of `A` vanishes, by injectivity
    have hK : A 0 - 2 * A 1 + A 2 = 0 := by
      by_contra hK
      by_cases hL : -3 * A 0 + 4 * A 1 - A 2 = 0
      · apply hAinj 1 (-1) hm1
        have em := hquad (-1)
        have : 2 * (A 1 - A (-1)) = 0 := by linear_combination -em + 2 * hL
        have := (mul_eq_zero.mp this).resolve_left h2
        linear_combination this
      · set y := -(-3 * A 0 + 4 * A 1 - A 2) * (A 0 - 2 * A 1 + A 2)⁻¹ with hy
        have hKy : (A 0 - 2 * A 1 + A 2) * y = -(-3 * A 0 + 4 * A 1 - A 2) := by
          calc (A 0 - 2 * A 1 + A 2) * y = -(-3 * A 0 + 4 * A 1 - A 2) *
                ((A 0 - 2 * A 1 + A 2)⁻¹ * (A 0 - 2 * A 1 + A 2)) := by rw [hy]; ring
            _ = -(-3 * A 0 + 4 * A 1 - A 2) := by rw [inv_mul_cancel₀ hK, mul_one]
        have hy0 : y ≠ 0 := by
          rw [hy]; exact mul_ne_zero (neg_ne_zero.mpr hL) (inv_ne_zero hK)
        apply hAinj 0 y (Ne.symm hy0)
        have ey := hquad y
        have : 2 * (A 0 - A y) = 0 := by linear_combination -ey - y * hKy
        have := (mul_eq_zero.mp this).resolve_left h2
        linear_combination this
    have hA3 : 2 * A 3 = 6 * A 1 - 4 * A 0 := by
      have := hquad 3
      linear_combination this + 6 * hK
    have hA10 : A 1 - A 0 ≠ 0 := sub_ne_zero.mpr (hAinj 1 0 h1)
    have h24 : (24 : ZMod p) ≠ 0 := by
      rw [show (24 : ZMod p) = 2 * 2 * 2 * 3 by norm_num]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3
    obtain ⟨SB, hSB⟩ : ∃ SB : ZMod p, SB = -2 * B 0 + 6 * B 1 - 6 * B 2 + 2 * B 3 :=
      ⟨_, rfl⟩
    by_cases hSB0 : SB = 0
    · -- Case B2: the reordered walk has holonomy zero
      refine quadrangleLift_c8_of_reordered hp h5 g ?_
      rw [hhol]
      linear_combination 10 * hA3 - 36 * hK + hSB0 - hSB
    · -- Case B1: solve for the step `t`
      have hden : 24 * (A 1 - A 0) ≠ 0 := mul_ne_zero h24 hA10
      obtain ⟨t, ht⟩ : ∃ t : ZMod p, t * (24 * (A 1 - A 0)) = SB :=
        ⟨SB * (24 * (A 1 - A 0))⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hden, mul_one]⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hSB0 (by rw [← ht, zero_mul])
      have hx0 : (3 : ZMod p) ≠ 0 := h3
      have hx1 : (3 : ZMod p) ≠ 1 := fun h => h2 (by linear_combination h)
      have hx2 : (3 : ZMod p) ≠ 2 := fun h => h1 (by linear_combination h)
      refine quadrangleLift_c8_of_main hp g 3 0 t h2 hx0 hx1 hx2 ht0 ?_
      rw [hhol]
      simp only [mw₀, mw₁, mw₂]
      linear_combination (-t) * ht - 12 * t ^ 2 * hK - 2 * t ^ 2 * hA3 - t * hSB

/-! ## The theorem -/

/-- Prime-field quadrangle-lift obstruction: for every prime `p ≥ 5` for which the
planar-function theorem holds (Gluck 1990, Rónyai–Szőnyi 1989, Hiramine 1989: all odd primes)
and every `g : F_p² → F_p`, the graph `BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an
`8`-cycle. -/
theorem quadrangleLift_contains_C8 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hGH : PlanarFunctionsQuadratic p) (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) := by
  by_cases hplan : ∀ b b' : ZMod p, b ≠ b' → IsPlanar fun a => g a b - g a b'
  · exact quadrangleLift_contains_C8_of_quadratic p hp h5 g
      (fun b b' h => hGH _ (hplan b b' h))
  · push Not at hplan
    obtain ⟨b, b', hbb, hnp⟩ := hplan
    exact quadrangleLift_contains_C8_of_not_planar p hp g b b' hbb hnp

/-! ## The lift of the biaffine part of `W(p)` -/

/-- The isomorphism `BΓ₄(F_p; p₁l₁, p₁l₂, g(p₁, l₁)) ≅ BΓ₄(F_p; p₁l₁, p₁l₁², g(l₁, p₁))`:
the point `(a, p₂, p₃, p₄)` goes to the line `[a, p₂, p₃ + a p₂, p₄]` and the line
`[b, l₂, l₃, l₄]` to the point `(b, l₂, l₃, l₄)`. -/
def biaffineIsoEquiv (p : ℕ) :
    (ZMod p × ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p × ZMod p × ZMod p) ≃
      (ZMod p × ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p × ZMod p × ZMod p) where
  toFun
    | Sum.inl Q => Sum.inr (Q.1, Q.2.1, Q.2.2.1 + Q.1 * Q.2.1, Q.2.2.2)
    | Sum.inr M => Sum.inl M
  invFun
    | Sum.inl M => Sum.inr M
    | Sum.inr L => Sum.inl (L.1, L.2.1, L.2.2.1 - L.1 * L.2.1, L.2.2.2)
  left_inv := by
    rintro (⟨a, b, c, d⟩ | M)
    · simp
    · rfl
  right_inv := by
    rintro (M | ⟨a, b, c, d⟩)
    · rfl
    · simp

theorem biaffineQuadrangleLift_iso (p : ℕ) (g : ZMod p → ZMod p → ZMod p) :
    Nonempty (SimpleGraph.Iso (biaffineQuadrangleLift p g)
      (quadrangleLift p fun x y => g y x)) := by
  refine ⟨⟨biaffineIsoEquiv p, ?_⟩⟩
  rintro (⟨a, x₂, x₃, x₄⟩ | ⟨b, y₂, y₃, y₄⟩) (⟨a', x₂', x₃', x₄'⟩ | ⟨b', y₂', y₃', y₄'⟩)
  · simp only [biaffineIsoEquiv, Equiv.coe_fn_mk, quadrangleLift, biaffineQuadrangleLift]
    exact iff_of_false (bg4Graph_not_adj_inr_inr _ _) (bg4Graph_not_adj_inl_inl _ _)
  · simp only [biaffineIsoEquiv, Equiv.coe_fn_mk, quadrangleLift, biaffineQuadrangleLift,
      bg4Graph_adj_inr_inl, bg4Graph_adj_inl_inr, bg4Incident]
    constructor
    · rintro ⟨e₂, e₃, e₄⟩
      exact ⟨by linear_combination e₂, by linear_combination e₃ - a * e₂, by linear_combination e₄⟩
    · rintro ⟨e₂, e₃, e₄⟩
      exact ⟨by linear_combination e₂, by linear_combination e₃ + a * e₂, by linear_combination e₄⟩
  · simp only [biaffineIsoEquiv, Equiv.coe_fn_mk, quadrangleLift, biaffineQuadrangleLift,
      bg4Graph_adj_inr_inl, bg4Graph_adj_inl_inr, bg4Incident]
    constructor
    · rintro ⟨e₂, e₃, e₄⟩
      exact ⟨by linear_combination e₂, by linear_combination e₃ - a' * e₂, by linear_combination e₄⟩
    · rintro ⟨e₂, e₃, e₄⟩
      exact ⟨by linear_combination e₂, by linear_combination e₃ + a' * e₂, by linear_combination e₄⟩
  · simp only [biaffineIsoEquiv, Equiv.coe_fn_mk, quadrangleLift, biaffineQuadrangleLift]
    exact iff_of_false (bg4Graph_not_adj_inl_inl _ _) (bg4Graph_not_adj_inr_inr _ _)

/-- Prime-field quadrangle-lift obstruction for the lift of the biaffine part
`BΓ₃(F_p; p₁l₁, p₁l₂)` of `W(p)`. -/
theorem biaffineQuadrangleLift_contains_C8 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hGH : PlanarFunctionsQuadratic p) (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (biaffineQuadrangleLift p g) := by
  obtain ⟨e⟩ := biaffineQuadrangleLift_iso p g
  exact (quadrangleLift_contains_C8 p hp h5 hGH _).trans e.symm.isContained

end GeneralizedQuadrangleC8Lift
