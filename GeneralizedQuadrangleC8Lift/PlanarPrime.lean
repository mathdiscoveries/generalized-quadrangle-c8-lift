/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.Quadrangle

set_option autoImplicit false

/-!
# The planar-function theorem over every odd prime field `F_p`

This module proves `PlanarFunctionsQuadratic p` unconditionally for every odd prime `p ≥ 3`
(`planarFunctionsQuadratic_all_odd_prime`), discharging the sole external hypothesis of
`quadrangleLift_contains_C8` and `biaffineQuadrangleLift_contains_C8` to yield
`quadrangleLift_contains_C8_unconditional` and
`biaffineQuadrangleLift_contains_C8_unconditional`.

The proof follows the algebraic degree bound of Beierle and Beyne (arXiv:2407.04570),
specialized to prime fields `F_p` via purely elementary arithmetic in the cyclotomic
quotient ring `ℤ[X] / (Φ_p(X))` (avoiding `p`-adic numbers, Teichmüller lifts, and
Stickelberger's theorem). Writing `ζ = X mod Φ_p(X)` and `π = ζ - 1`:

1. `p = U · π^(p - 1)` for a unit `U` reducing to `(p - 1)! ≡ -1 (mod p)` under `ζ ↦ 1`,
   and for any planar `f : F_p → F_p` and `u ≠ 0`, the character sum
   `S(u, v) = ∑_x ζ^(u f(x) - v x)` satisfies `S(u, v) · conj(S(u, v)) = p`, so
   `π^((p - 1) / 2) ∣ S(u, v)`.
2. Starting from `B(0, y) = 0` for `y ≠ 0`, a three-line telescoping binomial recurrence
   shows that for every `1 ≤ k ≤ p - 2`, the weighted sum
   `B(k, y) = ∑_{u < p} C(u, k) ζ^(u y)` is divisible by `π^(p - 1 - k)` with quotient
   reducing modulo `π` to `(-1)^k y^(p - 1 - k)` (the formula requires `k ≥ 1`, while at
   `k = p - 1` one has `B(p - 1, y) ≡ 1 (mod π)` directly).
3. Evaluating `∑_{u, v} C(u, p - 1 - e) C(v, j) S(u, v)` in two ways yields
   `deg(f^e mod (X^p - X)) ≤ e + (p - 1) / 2` for every `1 ≤ e ≤ p - 2`.
4. Every planar `f` has degree `d ≥ 2` (affine functions have constant differences), so
   at `p = 3` (`d ≤ p - 1 = 2`) this already gives `d = 2`. For `p ≥ 5`, setting `e = 1`
   gives `2 ≤ d ≤ (p + 1) / 2`; `d = (p + 1) / 2` is ruled out because
   `(P(X + 1) - P(X))^2` has degree `p - 1` yet sums over `F_p` to `∑_y y^2 = 0` (which
   uses `2 < p - 1`, i.e., `p ≥ 5`; at `p = 3` quadratic planar functions attain degree
   `(p + 1) / 2 = 2`); and every `3 ≤ d ≤ (p - 1) / 2` violates the bound at
   `e = ⌊(p - 1) / d⌋`. Hence `d = 2`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

open Polynomial Finset

section CyclotomicHelpers

private noncomputable abbrev phiPoly (p : ℕ) : Polynomial ℤ :=
  Polynomial.cyclotomic p ℤ

private abbrev CycRing (p : ℕ) : Type :=
  Polynomial ℤ ⧸ Ideal.span ({phiPoly p} : Set (Polynomial ℤ))

private noncomputable def mkCyc (p : ℕ) : Polynomial ℤ →+* CycRing p :=
  Ideal.Quotient.mk (Ideal.span ({phiPoly p} : Set (Polynomial ℤ)))

private noncomputable def zeta (p : ℕ) : CycRing p :=
  mkCyc p Polynomial.X

private noncomputable def pi (p : ℕ) : CycRing p :=
  zeta p - 1

private lemma phiPoly_eq_sum (p : ℕ) (hp : p.Prime) :
    phiPoly p = ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  exact Polynomial.cyclotomic_prime ℤ p

private lemma isDomain_cycRing (p : ℕ) (hp : p.Prime) : IsDomain (CycRing p) := by
  have hirr : Irreducible (phiPoly p) := Polynomial.cyclotomic.irreducible hp.pos
  have hprime : Prime (phiPoly p) := hirr.prime
  have : (Ideal.span ({phiPoly p} : Set (Polynomial ℤ))).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  exact Ideal.Quotient.isDomain _

private lemma mkCyc_phiPoly (p : ℕ) : mkCyc p (phiPoly p) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private lemma sum_zeta_range (p : ℕ) (hp : p.Prime) :
    ∑ i ∈ Finset.range p, zeta p ^ i = 0 := by
  have h := congr_arg (mkCyc p) (phiPoly_eq_sum p hp)
  rw [mkCyc_phiPoly p, map_sum] at h
  simpa [zeta] using h.symm

private lemma zeta_pow_p (p : ℕ) (hp : p.Prime) : zeta p ^ p = 1 := by
  have hmul : phiPoly p * (Polynomial.X - 1) = Polynomial.X ^ p - 1 := by
    rw [phiPoly_eq_sum p hp, geom_sum_mul]
  have h0 : mkCyc p (Polynomial.X ^ p - 1) = 0 := by
    rw [← hmul, map_mul, mkCyc_phiPoly, zero_mul]
  simp only [map_sub, map_pow, map_one] at h0
  exact sub_eq_zero.mp h0

private lemma zeta_pow_mod (p : ℕ) (hp : p.Prime) (n : ℕ) :
    zeta p ^ (n % p) = zeta p ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, zeta_pow_p p hp, one_pow, one_mul]

private lemma zeta_ne_one (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : zeta p ≠ 1 := by
  intro h1
  have h0 : mkCyc p (Polynomial.X - 1) = 0 := by
    simp only [map_sub, map_one]
    exact sub_eq_zero.mpr h1
  have hdvd : phiPoly p ∣ (Polynomial.X - 1 : Polynomial ℤ) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hX1 : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hdeg : (phiPoly p).natDegree ≤ (Polynomial.X - 1 : Polynomial ℤ).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hX1
  have hdeg_phi : (phiPoly p).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hdeg_X1 : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C (1 : ℤ)
  omega

private lemma pi_ne_zero (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : pi p ≠ 0 :=
  sub_ne_zero.mpr (zeta_ne_one p hp h3)

private lemma zeta_ne_zero (p : ℕ) (hp : p.Prime) : zeta p ≠ 0 := by
  intro hz
  have h1 := zeta_pow_p p hp
  rw [hz, zero_pow hp.ne_zero] at h1
  have := isDomain_cycRing p hp
  exact zero_ne_one h1

private lemma natCast_sub_one (p : ℕ) (hp : p.Prime) :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

private noncomputable def zpow (p : ℕ) (a : ZMod p) : CycRing p :=
  zeta p ^ a.val

private lemma zpow_zero (p : ℕ) : zpow p 0 = 1 := by
  simp [zpow]

private lemma zpow_natCast (p : ℕ) (hp : p.Prime) (n : ℕ) :
    zpow p (n : ZMod p) = zeta p ^ n := by
  unfold zpow
  rw [ZMod.val_natCast, zeta_pow_mod p hp]

private lemma zpow_add (p : ℕ) (hp : p.Prime) (a b : ZMod p) :
    zpow p (a + b) = zpow p a * zpow p b := by
  have : Fact p.Prime := ⟨hp⟩
  unfold zpow
  rw [ZMod.val_add, zeta_pow_mod p hp, pow_add]

private lemma zpow_neg_mul (p : ℕ) (hp : p.Prime) (a : ZMod p) :
    zpow p (-a) * zpow p a = 1 := by
  rw [← zpow_add p hp, neg_add_cancel, zpow_zero]

private lemma sum_zpow_univ (p : ℕ) [NeZero p] (hp : p.Prime) :
    ∑ x : ZMod p, zpow p x = 0 := by
  have h : ∑ x : ZMod p, zpow p x = ∑ i ∈ Finset.range p, zeta p ^ i := by
    refine Finset.sum_bij (fun (x : ZMod p) _ => x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x₁ _ x₂ _ hval
      exact ZMod.val_injective p hval
    · intro i hi
      refine ⟨(i : ZMod p), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
    · intro x _
      rfl
  rw [h, sum_zeta_range p hp]

private lemma sum_zpow_mul_eq_zero (p : ℕ) [NeZero p] (hp : p.Prime) (u : ZMod p) (hu : u ≠ 0) :
    ∑ x : ZMod p, zpow p (u * x) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Equiv.sum_comp (Equiv.mulLeft₀ u hu) (zpow p)
  simpa [Equiv.mulLeft₀] using h.trans (sum_zpow_univ p hp)

private noncomputable def evalMod (p : ℕ) (hp : p.Prime) : CycRing p →+* ZMod p :=
  Ideal.Quotient.lift (Ideal.span ({phiPoly p} : Set (Polynomial ℤ)))
    (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) (1 : ZMod p))
    (fun f hf => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      simp only [map_mul]
      have hphi : Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) (1 : ZMod p)
          (phiPoly p) = 0 := by
        rw [phiPoly_eq_sum p hp, map_sum]
        simp
      rw [hphi, zero_mul])

private lemma evalMod_mkCyc (p : ℕ) (hp : p.Prime) (f : Polynomial ℤ) :
    evalMod p hp (mkCyc p f) =
      Polynomial.eval₂ (Int.castRingHom (ZMod p)) (1 : ZMod p) f :=
  rfl

private lemma evalMod_zeta (p : ℕ) (hp : p.Prime) : evalMod p hp (zeta p) = 1 := by
  simp [zeta, evalMod_mkCyc]

private lemma evalMod_pi (p : ℕ) (hp : p.Prime) : evalMod p hp (pi p) = 0 := by
  simp [pi, evalMod_zeta]

private lemma evalMod_zpow (p : ℕ) (hp : p.Prime) (a : ZMod p) :
    evalMod p hp (zpow p a) = 1 := by
  simp [zpow, evalMod_zeta]

private noncomputable def conjCyc (p : ℕ) (hp : p.Prime) : CycRing p →+* CycRing p :=
  Ideal.Quotient.lift (Ideal.span ({phiPoly p} : Set (Polynomial ℤ)))
    (Polynomial.eval₂RingHom (Int.castRingHom (CycRing p)) (zeta p ^ (p - 1)))
    (fun f hf => by
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      simp only [map_mul]
      have hphi : Polynomial.eval₂RingHom (Int.castRingHom (CycRing p)) (zeta p ^ (p - 1))
          (phiPoly p) = 0 := by
        have hphi_eq := congr_arg
          (Polynomial.eval₂RingHom (Int.castRingHom (CycRing p)) (zeta p ^ (p - 1)))
          (phiPoly_eq_sum p hp)
        rw [hphi_eq, map_sum]
        have hstep : ∀ i ∈ Finset.range p,
            Polynomial.eval₂RingHom (Int.castRingHom (CycRing p)) (zeta p ^ (p - 1))
              ((Polynomial.X : Polynomial ℤ) ^ i) =
              zpow p ((-1 : ZMod p) * (i : ZMod p)) := by
          intro i _
          have hX : Polynomial.eval₂RingHom (Int.castRingHom (CycRing p)) (zeta p ^ (p - 1))
              Polynomial.X = zeta p ^ (p - 1) := by simp
          rw [map_pow, hX, ← pow_mul, ← zpow_natCast p hp]
          congr 1
          push_cast
          rw [natCast_sub_one p hp]
        rw [Finset.sum_congr rfl hstep]
        have hbij : ∑ i ∈ Finset.range p, zpow p ((-1 : ZMod p) * (i : ZMod p)) =
            ∑ x : ZMod p, zpow p ((-1 : ZMod p) * x) := by
          refine Finset.sum_bij (fun i _ => (i : ZMod p)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 := congr_arg ZMod.val heq
            rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi₁),
              ZMod.val_natCast_of_lt (Finset.mem_range.mp hi₂)] at h1
          · intro x _
            exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
          · intro _ _; rfl
        rw [hbij]
        exact sum_zpow_mul_eq_zero p hp (-1) (neg_ne_zero.mpr one_ne_zero)
      rw [hphi, zero_mul])

private lemma conjCyc_zeta (p : ℕ) (hp : p.Prime) :
    conjCyc p hp (zeta p) = zeta p ^ (p - 1) := by
  change Polynomial.eval₂RingHom (Int.castRingHom (CycRing p)) (zeta p ^ (p - 1)) Polynomial.X = _
  simp

private lemma conjCyc_zpow (p : ℕ) (hp : p.Prime) (a : ZMod p) :
    conjCyc p hp (zpow p a) = zpow p (-a) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold zpow
  rw [map_pow, conjCyc_zeta, ← pow_mul, ← zpow_natCast p hp]
  congr 1
  push_cast
  rw [natCast_sub_one p hp, ZMod.natCast_zmod_val, neg_one_mul]

private lemma conjCyc_pi (p : ℕ) (hp : p.Prime) :
    conjCyc p hp (pi p) = -(zeta p ^ (p - 1)) * pi p := by
  unfold pi
  rw [map_sub, conjCyc_zeta, map_one]
  have hmul : zeta p ^ (p - 1) * zeta p = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, zeta_pow_p p hp]
  linear_combination hmul

private lemma evalMod_conjCyc (p : ℕ) (hp : p.Prime) (x : CycRing p) :
    evalMod p hp (conjCyc p hp x) = evalMod p hp x := by
  have hcomp : (evalMod p hp).comp (conjCyc p hp) = evalMod p hp := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext'
    · ext; simp
    · simp only [RingHom.comp_apply]
      change evalMod p hp (conjCyc p hp (zeta p)) = evalMod p hp (zeta p)
      rw [conjCyc_zeta, map_pow, evalMod_zeta, one_pow]
  exact RingHom.congr_fun hcomp x

private noncomputable def cycUnit (p : ℕ) (k : ℕ) : CycRing p :=
  ∑ r ∈ Finset.range k, zeta p ^ r

private lemma cycUnit_mul_pi (p : ℕ) (k : ℕ) :
    cycUnit p k * pi p = zeta p ^ k - 1 := by
  unfold cycUnit pi
  exact geom_sum_mul (zeta p) k

private lemma evalMod_cycUnit (p : ℕ) (hp : p.Prime) (k : ℕ) :
    evalMod p hp (cycUnit p k) = (k : ZMod p) := by
  unfold cycUnit
  rw [map_sum]
  simp [evalMod_zeta]

private lemma cycUnit_isUnit (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (k : ℕ)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    ∃ v : CycRing p, cycUnit p k * v = 1 ∧ evalMod p hp v = (k : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have := isDomain_cycRing p hp
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let j : ℕ := ((k : ZMod p)⁻¹).val
  let v : CycRing p := ∑ s ∈ Finset.range j, (zeta p ^ k) ^ s
  have hkj_mod : (k * j) % p = 1 := by
    have hcast : ((k * j : ℕ) : ZMod p) = 1 := by
      push_cast
      dsimp only [j]
      rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hk0]
    have hval := congr_arg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have hv_mul : cycUnit p k * v = 1 := by
    apply mul_right_cancel₀ (pi_ne_zero p hp h3)
    calc
      (cycUnit p k * v) * pi p = v * (cycUnit p k * pi p) := by ring
      _ = v * (zeta p ^ k - 1) := by rw [cycUnit_mul_pi]
      _ = (zeta p ^ k) ^ j - 1 := geom_sum_mul (zeta p ^ k) j
      _ = zeta p ^ (k * j) - 1 := by rw [← pow_mul]
      _ = zeta p ^ ((k * j) % p) - 1 := by rw [zeta_pow_mod p hp]
      _ = 1 * pi p := by rw [hkj_mod, pow_one, one_mul]; rfl
  refine ⟨v, hv_mul, ?_⟩
  have hev := congr_arg (evalMod p hp) hv_mul
  rw [map_mul, evalMod_cycUnit p hp k, map_one] at hev
  exact eq_inv_of_mul_eq_one_right hev

private lemma zeta_pow_inj_on_range (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    Set.InjOn (fun k : ℕ => zeta p ^ k) (Finset.range p : Set ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  have := isDomain_cycRing p hp
  have haux : ∀ a b : ℕ, a < p → b < p → zeta p ^ a = zeta p ^ b → a < b → False := by
    intro a b ha hb hab hlt
    have hdiff : zeta p ^ (b - a) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero a (zeta_ne_zero p hp))
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hab]
    have hd_pos : 1 ≤ b - a := by omega
    have hd_lt : b - a < p := by omega
    have hd0 : ((b - a : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ b - a := (ZMod.natCast_eq_zero_iff (b - a) p).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    let m : ℕ := (((b - a : ℕ) : ZMod p)⁻¹).val
    have hm_mod : ((b - a) * m) % p = 1 := by
      have hcast : (((b - a) * m : ℕ) : ZMod p) = 1 := by
        push_cast
        dsimp only [m]
        rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hd0]
      have hval := congr_arg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have h1 : zeta p = 1 := by
      calc
        zeta p = zeta p ^ (((b - a) * m) % p) := by rw [hm_mod, pow_one]
        _ = zeta p ^ ((b - a) * m) := zeta_pow_mod p hp _
        _ = (zeta p ^ (b - a)) ^ m := pow_mul _ _ _
        _ = 1 := by rw [hdiff, one_pow]
    exact zeta_ne_one p hp h3 h1
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  dsimp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact haux i j hi hj hij hlt
  · exact haux j i hj hi hij.symm hlt

private lemma prod_one_sub_zeta (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    ∏ k ∈ Finset.Ico 1 p, (1 - zeta p ^ k) = (p : CycRing p) := by
  classical
  have := isDomain_cycRing p hp
  let f : Polynomial (CycRing p) := Polynomial.X ^ p - 1
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_deg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  let s : Finset (CycRing p) := (Finset.range p).image (fun k => zeta p ^ k)
  have hs_card : s.card = p := by
    rw [Finset.card_image_of_injOn (zeta_pow_inj_on_range p hp h3), Finset.card_range]
  have hs_le : s.val ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ s
    · have hcount1 : s.val.count a = 1 := Multiset.count_eq_one_of_mem s.nodup ha
      rw [hcount1]
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      have hroot : f.IsRoot (zeta p ^ k) := by
        simp only [Polynomial.IsRoot.def, f, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
        rw [← pow_mul, mul_comm, pow_mul, zeta_pow_p p hp, one_pow, sub_self]
      have hmem : zeta p ^ k ∈ f.roots := (Polynomial.mem_roots hf_ne).mpr hroot
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
    · have hcount0 : s.val.count a = 0 := Multiset.count_eq_zero.mpr ha
      rw [hcount0]
      exact Nat.zero_le _
  have hroots_eq : f.roots = s.val := by
    have hle_card : f.roots.card ≤ s.val.card := by
      calc
        f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
        _ = p := hf_deg
        _ = s.val.card := hs_card.symm
    exact (Multiset.eq_of_le_of_card_le hs_le hle_card).symm
  have hprod_all : f = ∏ k ∈ Finset.range p,
      (Polynomial.X - Polynomial.C (zeta p ^ k)) := by
    have hcard_roots : f.roots.card = f.natDegree := by
      rw [hroots_eq, hf_deg]
      exact hs_card
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf_monic hcard_roots
    rw [hroots_eq] at h1
    change (s.val.map fun a => Polynomial.X - Polynomial.C a).prod = f at h1
    rw [← h1]
    change ∏ a ∈ s, (Polynomial.X - Polynomial.C a) = _
    exact Finset.prod_image (fun x hx y hy h => zeta_pow_inj_on_range p hp h3 hx hy h)
  have hrange_split : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  have hprod_split : (Polynomial.X - 1 : Polynomial (CycRing p)) *
      (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (CycRing p)) ^ i) =
      (Polynomial.X - 1 : Polynomial (CycRing p)) *
        ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (zeta p ^ k)) := by
    have hL : (Polynomial.X - 1 : Polynomial (CycRing p)) *
        (∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (CycRing p)) ^ i) = f := by
      have hg := geom_sum_mul (Polynomial.X : Polynomial (CycRing p)) p
      dsimp only [f]
      linear_combination hg
    rw [hL, hprod_all, hrange_split, Finset.prod_insert hnotmem, pow_zero, map_one]
  have hpoly_eq : ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (CycRing p)) ^ i =
      ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (zeta p ^ k)) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : CycRing p)) hprod_split
  have heval := congr_arg (Polynomial.eval (1 : CycRing p)) hpoly_eq
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C] at heval
  exact heval.symm

private noncomputable def bigU (p : ℕ) : CycRing p :=
  ∏ k ∈ Finset.Ico 1 p, cycUnit p k

private lemma p_eq_bigU_mul_pi_pow (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    (p : CycRing p) = bigU p * pi p ^ (p - 1) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have heven : Even (p - 1) := by
    rw [Nat.even_iff]
    omega
  have hprod := prod_one_sub_zeta p hp h3
  have hrew : ∏ k ∈ Finset.Ico 1 p, (1 - zeta p ^ k) =
      ∏ k ∈ Finset.Ico 1 p, (((-1 : CycRing p) * cycUnit p k) * pi p) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have hm := cycUnit_mul_pi p k
    linear_combination hm
  have hneg1 : (-1 : CycRing p) ^ (p - 1) = 1 := by
    rcases heven with ⟨m, hm⟩
    rw [hm, ← two_mul, pow_mul, show (-1 : CycRing p) ^ 2 = 1 by ring, one_pow]
  rw [hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const, Nat.card_Ico 1 p] at hprod
  change ((-1 : CycRing p) ^ (p - 1) * bigU p) * pi p ^ (p - 1) = (p : CycRing p) at hprod
  linear_combination -hprod + (bigU p * pi p ^ (p - 1)) * hneg1

private lemma evalMod_bigU (p : ℕ) (hp : p.Prime) :
    evalMod p hp (bigU p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold bigU
  rw [map_prod]
  have hstep : ∏ k ∈ Finset.Ico 1 p, evalMod p hp (cycUnit p k) =
      ((p - 1).factorial : ZMod p) := by
    have hcongr : ∏ k ∈ Finset.Ico 1 p, evalMod p hp (cycUnit p k) =
        ∏ k ∈ Finset.Ico 1 p, (k : ZMod p) :=
      Finset.prod_congr rfl fun k _ => evalMod_cycUnit p hp k
    rw [hcongr, ← Nat.cast_prod]
    congr 1
    have hIco : Finset.Ico 1 p = Finset.Ico 1 ((p - 1) + 1) := by
      rw [Nat.sub_add_cancel hp.one_lt.le]
    rw [hIco]
    exact Finset.prod_Ico_id_eq_factorial (p - 1)
  rw [hstep]
  exact ZMod.wilsons_lemma p

private lemma pi_dvd_iff_evalMod_eq_zero (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p)
    (x : CycRing p) :
    pi p ∣ x ↔ evalMod p hp x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, evalMod_pi, zero_mul]
  · intro hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf1 : ((f.eval 1 : ℤ) : ZMod p) = 0 := by
      have h := hx
      change Polynomial.eval₂ (Int.castRingHom (ZMod p)) (1 : ZMod p) f = 0 at h
      have hev : Polynomial.eval₂ (Int.castRingHom (ZMod p)) (1 : ZMod p) f =
          ((f.eval 1 : ℤ) : ZMod p) := by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rwa [hev] at h
    have hdvd_p : (p : ℤ) ∣ f.eval 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval 1) p).mp hf1
    obtain ⟨m, hm⟩ := hdvd_p
    have hsub_dvd : (Polynomial.X - 1 : Polynomial ℤ) ∣ f - Polynomial.C (f.eval 1) := by
      rw [← map_one Polynomial.C, Polynomial.dvd_iff_isRoot]
      simp
    obtain ⟨q, hq⟩ := hsub_dvd
    have hf_eq : f = Polynomial.C (f.eval 1) + (Polynomial.X - 1) * q :=
      eq_add_of_sub_eq' hq
    have hmk : mkCyc p f = (p : CycRing p) * (m : CycRing p) + pi p * mkCyc p q := by
      conv_lhs => rw [hf_eq]
      simp only [map_add, map_mul, map_sub, map_one, hm, map_natCast]
      rfl
    have hpi_p : pi p ∣ (p : CycRing p) := by
      rw [p_eq_bigU_mul_pi_pow p hp h3]
      have hpow : pi p ^ (p - 1) = pi p * pi p ^ (p - 2) := by
        conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
      rw [hpow]
      exact ⟨bigU p * pi p ^ (p - 2), by ring⟩
    change pi p ∣ mkCyc p f
    rw [hmk]
    exact dvd_add (dvd_mul_of_dvd_left hpi_p _) (dvd_mul_right _ _)

private lemma pow_pi_dvd_of_mul_conj_eq_p (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p)
    (x : CycRing p) (hx : x * conjCyc p hp x = (p : CycRing p)) :
    pi p ^ ((p - 1) / 2) ∣ x := by
  have : Fact p.Prime := ⟨hp⟩
  have := isDomain_cycRing p hp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  suffices h : ∀ k : ℕ, k ≤ (p - 1) / 2 → pi p ^ k ∣ x from h _ le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    obtain ⟨y, hy⟩ := ih (by omega)
    have hconj_pi : conjCyc p hp (pi p ^ k) =
        (-(zeta p ^ (p - 1))) ^ k * pi p ^ k := by
      rw [map_pow, conjCyc_pi p hp, mul_pow]
    have hmul : (-(zeta p ^ (p - 1))) ^ k * pi p ^ (2 * k) * (y * conjCyc p hp y) =
        pi p ^ (2 * k) * (pi p ^ (p - 1 - 2 * k) * bigU p) := by
      calc
        (-(zeta p ^ (p - 1))) ^ k * pi p ^ (2 * k) * (y * conjCyc p hp y)
            = (pi p ^ k * y) * ((-(zeta p ^ (p - 1))) ^ k * pi p ^ k * conjCyc p hp y) := by
              rw [show 2 * k = k + k by omega, pow_add]; ring
        _ = x * conjCyc p hp x := by
              conv_rhs => rw [hy, map_mul, hconj_pi]
        _ = (p : CycRing p) := hx
        _ = bigU p * pi p ^ (p - 1) := p_eq_bigU_mul_pi_pow p hp h3
        _ = pi p ^ (2 * k) * (pi p ^ (p - 1 - 2 * k) * bigU p) := by
              have hsplit : p - 1 = 2 * k + (p - 1 - 2 * k) := by omega
              conv_lhs => rw [hsplit, pow_add]
              ring
    have hcancel : (-(zeta p ^ (p - 1))) ^ k * (y * conjCyc p hp y) =
        pi p ^ (p - 1 - 2 * k) * bigU p := by
      apply mul_left_cancel₀ (pow_ne_zero (2 * k) (pi_ne_zero p hp h3))
      linear_combination hmul
    have hrem : 1 ≤ p - 1 - 2 * k := by omega
    have hev := congr_arg (evalMod p hp) hcancel
    rw [map_mul, map_pow, map_neg, map_pow, evalMod_zeta, one_pow,
      map_mul, evalMod_conjCyc p hp y, map_mul, map_pow, evalMod_pi,
      zero_pow (by omega), zero_mul] at hev
    have hneg_ne : ((-1 : ZMod p) ^ k) ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
    have hy2 : evalMod p hp y * evalMod p hp y = 0 := (mul_eq_zero.mp hev).resolve_left hneg_ne
    have hy0 : evalMod p hp y = 0 := mul_self_eq_zero.mp hy2
    obtain ⟨z, hz⟩ := (pi_dvd_iff_evalMod_eq_zero p hp h3 y).mpr hy0
    refine ⟨z, ?_⟩
    rw [hy, hz, pow_succ]
    ring

end CyclotomicHelpers

section BinomialSums

private noncomputable def binomSum (p : ℕ) (k : ℕ) (y : ZMod p) : CycRing p :=
  ∑ u ∈ Finset.range p, (Nat.choose u k : CycRing p) * zpow p ((u : ZMod p) * y)

private lemma binomSum_zero (p : ℕ) (hp : p.Prime) (y : ZMod p) (hy : y ≠ 0) :
    binomSum p 0 y = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold binomSum
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hbij : ∑ u ∈ Finset.range p, zpow p ((u : ZMod p) * y) =
      ∑ x : ZMod p, zpow p (y * x) := by
    refine Finset.sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      have hv := congr_arg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₂)] at hv
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro u _
      rw [mul_comm]
  rw [hbij]
  exact sum_zpow_mul_eq_zero p hp y hy

private lemma binomSum_recurrence (p : ℕ) (hp : p.Prime) (k : ℕ) (y : ZMod p) :
    (zpow p y - 1) * binomSum p (k + 1) y + zpow p y * binomSum p k y =
      (Nat.choose p (k + 1) : CycRing p) := by
  unfold binomSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ u ∈ Finset.range p,
      (zpow p y - 1) * ((Nat.choose u (k + 1) : CycRing p) * zpow p ((u : ZMod p) * y)) +
        zpow p y * ((Nat.choose u k : CycRing p) * zpow p ((u : ZMod p) * y)) =
      (Nat.choose (u + 1) (k + 1) : CycRing p) * zpow p (((u + 1 : ℕ) : ZMod p) * y) -
        (Nat.choose u (k + 1) : CycRing p) * zpow p ((u : ZMod p) * y) := by
    intro u _
    have hzp : zpow p (((u + 1 : ℕ) : ZMod p) * y) =
        zpow p y * zpow p ((u : ZMod p) * y) := by
      push_cast
      rw [add_mul, one_mul, zpow_add p hp, mul_comm]
    rw [hzp, Nat.choose_succ_succ u k, Nat.cast_add]
    ring
  rw [Finset.sum_congr rfl hterm]
  have htele := Finset.sum_range_sub
    (fun u => (Nat.choose u (k + 1) : CycRing p) * zpow p ((u : ZMod p) * y)) p
  rw [htele, Nat.choose_zero_succ, Nat.cast_zero, zero_mul, sub_zero]
  have hzp : zpow p ((p : ZMod p) * y) = 1 := by
    rw [ZMod.natCast_self, zero_mul, zpow_zero]
  rw [hzp, mul_one]

private lemma sum_range_choose_eq (p k : ℕ) :
    ∑ u ∈ Finset.range p, Nat.choose u k = Nat.choose p (k + 1) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma binomSum_factor_nonzero (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (y : ZMod p)
    (hy : y ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 →
      ∃ C : CycRing p,
        binomSum p k y = pi p ^ (p - 1 - k) * C ∧
        evalMod p hp C = (-1 : ZMod p) ^ k * y ^ (p - 1 - k) := by
  have : Fact p.Prime := ⟨hp⟩
  have := isDomain_cycRing p hp
  have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero (fun h0 => hy (by
    rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero]))
  have hy_lt : y.val < p := ZMod.val_lt y
  obtain ⟨vy, hvy_mul, hvy_eval⟩ := cycUnit_isUnit p hp h3 y.val hy_pos hy_lt
  have hvy_eval' : evalMod p hp vy = y⁻¹ := by
    rwa [ZMod.natCast_zmod_val] at hvy_eval
  have hz_sub : zpow p y - 1 = cycUnit p y.val * pi p := by
    unfold zpow
    exact (cycUnit_mul_pi p y.val).symm
  intro k
  induction k with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ hm
    by_cases hm0 : m = 0
    · subst hm0
      have hrec := binomSum_recurrence p hp 0 y
      rw [binomSum_zero p hp y hy, mul_zero, add_zero, Nat.choose_one_right, hz_sub,
        p_eq_bigU_mul_pi_pow p hp h3] at hrec
      have hpow : pi p ^ (p - 1) = pi p * pi p ^ (p - 2) := by
        conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
      rw [hpow] at hrec
      have hcancel : cycUnit p y.val * binomSum p 1 y = pi p ^ (p - 2) * bigU p := by
        apply mul_left_cancel₀ (pi_ne_zero p hp h3)
        linear_combination hrec
      refine ⟨vy * bigU p, ?_, ?_⟩
      · calc
          binomSum p 1 y = (cycUnit p y.val * vy) * binomSum p 1 y := by
            rw [hvy_mul, one_mul]
          _ = vy * (cycUnit p y.val * binomSum p 1 y) := by ring
          _ = pi p ^ (p - 1 - 1) * (vy * bigU p) := by
            rw [hcancel, show p - 1 - 1 = p - 2 by omega]; ring
      · rw [map_mul, hvy_eval', evalMod_bigU p hp]
        have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy
        have hinv : y⁻¹ = y ^ (p - 1 - 1) := by
          apply mul_left_cancel₀ hy
          rw [mul_inv_cancel₀ hy, ← pow_succ', show p - 1 - 1 + 1 = p - 1 by omega, hflt]
        rw [hinv, pow_one]
        ring
    · obtain ⟨Cprev, hBprev, hEvalprev⟩ := ih (by omega) (by omega)
      have hrec := binomSum_recurrence p hp m y
      rw [hz_sub, hBprev] at hrec
      have hdvd_ch : p ∣ Nat.choose p (m + 1) :=
        hp.dvd_choose_self (by omega) (by omega)
      obtain ⟨q, hq⟩ := hdvd_ch
      have hch_eq : (Nat.choose p (m + 1) : CycRing p) =
          pi p ^ (p - 1 - m) * (pi p ^ m * bigU p * (q : CycRing p)) := by
        rw [hq, Nat.cast_mul, p_eq_bigU_mul_pi_pow p hp h3]
        have hsplit : p - 1 = (p - 1 - m) + m := by omega
        conv_lhs => rw [hsplit, pow_add]
        ring
      have hpow_step : pi p ^ (p - 1 - m) = pi p * pi p ^ (p - 1 - (m + 1)) := by
        conv_lhs => rw [show p - 1 - m = (p - 1 - (m + 1)) + 1 by omega, pow_succ']
      have hcancel : cycUnit p y.val * binomSum p (m + 1) y =
          pi p ^ (p - 1 - (m + 1)) *
            (pi p ^ m * bigU p * (q : CycRing p) - zpow p y * Cprev) := by
        apply mul_left_cancel₀ (pi_ne_zero p hp h3)
        rw [hch_eq] at hrec
        have hrec' : cycUnit p y.val * pi p * binomSum p (m + 1) y =
            pi p ^ (p - 1 - m) *
              (pi p ^ m * bigU p * (q : CycRing p) - zpow p y * Cprev) := by
          linear_combination hrec
        rw [hpow_step] at hrec'
        linear_combination hrec'
      let Cnext : CycRing p :=
        vy * (pi p ^ m * bigU p * (q : CycRing p) - zpow p y * Cprev)
      refine ⟨Cnext, ?_, ?_⟩
      · calc
          binomSum p (m + 1) y = (cycUnit p y.val * vy) * binomSum p (m + 1) y := by
            rw [hvy_mul, one_mul]
          _ = vy * (cycUnit p y.val * binomSum p (m + 1) y) := by ring
          _ = pi p ^ (p - 1 - (m + 1)) * Cnext := by
            rw [hcancel]; dsimp only [Cnext]; ring
      · dsimp only [Cnext]
        rw [map_mul, hvy_eval', map_sub, map_mul, map_mul, map_pow, evalMod_pi,
          zero_pow hm0, zero_mul, zero_mul, zero_sub, map_mul, evalMod_zpow, one_mul,
          hEvalprev]
        have hpow_y : y ^ (p - 1 - m) = y * y ^ (p - 1 - (m + 1)) := by
          conv_lhs => rw [show p - 1 - m = (p - 1 - (m + 1)) + 1 by omega, pow_succ']
        rw [hpow_y, pow_succ]
        have hyinv : y⁻¹ * y = 1 := inv_mul_cancel₀ hy
        linear_combination (-((-1 : ZMod p) ^ m * y ^ (p - 1 - (m + 1)))) * hyinv

private lemma binomSum_factor (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (k : ℕ)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) (y : ZMod p) :
    ∃ C : CycRing p,
      binomSum p k y = pi p ^ (p - 1 - k) * C ∧
      evalMod p hp C = (-1 : ZMod p) ^ k * y ^ (p - 1 - k) := by
  by_cases hy : y = 0
  · subst hy
    have hsum : binomSum p k 0 = (Nat.choose p (k + 1) : CycRing p) := by
      unfold binomSum
      simp only [mul_zero, zpow_zero, mul_one, ← Nat.cast_sum]
      rw [sum_range_choose_eq]
    have hdvd : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (by omega) (by omega)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨pi p ^ k * bigU p * (q : CycRing p), ?_, ?_⟩
    · rw [hsum, hq, Nat.cast_mul, p_eq_bigU_mul_pi_pow p hp h3]
      have hsplit : p - 1 = (p - 1 - k) + k := by omega
      conv_lhs => rw [hsplit, pow_add]
      ring
    · rw [map_mul, map_mul, map_pow, evalMod_pi, zero_pow (by omega), zero_mul, zero_mul,
        zero_pow (by omega), mul_zero]
  · exact binomSum_factor_nonzero p hp h3 y hy k hk1 (by omega)

private lemma binomSum_top (p : ℕ) (hp : p.Prime) (y : ZMod p) :
    evalMod p hp (binomSum p (p - 1) y) = 1 := by
  unfold binomSum
  rw [Finset.sum_eq_single (p - 1)]
  · rw [Nat.choose_self, Nat.cast_one, one_mul, evalMod_zpow]
  · intro u hu hne
    have hlt : u < p - 1 := by
      have := Finset.mem_range.mp hu
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by have := hp.one_lt; omega)) hnot

end BinomialSums

section DegreeBound

private noncomputable def charSum (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) (u v : ZMod p) :
    CycRing p :=
  ∑ x : ZMod p, zpow p (u * f x - v * x)

private lemma charSum_mul_conj (p : ℕ) [NeZero p] (hp : p.Prime) (f : ZMod p → ZMod p)
    (hf : IsPlanar f) (u v : ZMod p) (hu : u ≠ 0) :
    charSum p f u v * conjCyc p hp (charSum p f u v) = (p : CycRing p) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold charSum
  rw [map_sum, Finset.sum_mul_sum]
  have h1 : ∀ x : ZMod p, ∀ y : ZMod p,
      zpow p (u * f x - v * x) * conjCyc p hp (zpow p (u * f y - v * y)) =
      zpow p (u * (f x - f y) - v * (x - y)) := by
    intro x y
    rw [conjCyc_zpow p hp, ← zpow_add p hp]
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hshift : ∀ y : ZMod p,
      ∑ x : ZMod p, zpow p (u * (f x - f y) - v * (x - y)) =
      ∑ s : ZMod p, zpow p (-v * s) * zpow p (u * (f (y + s) - f y)) := by
    intro y
    have h := Equiv.sum_comp (Equiv.addLeft y)
      (fun x => zpow p (u * (f x - f y) - v * (x - y)))
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    change zpow p (u * (f (y + s) - f y) - v * ((y + s) - y)) = _
    rw [← zpow_add p hp]
    congr 1
    ring
  simp_rw [hshift]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp [zpow_zero, ZMod.card]
  · intro s _ hs
    have hbij : ∑ y : ZMod p, zpow p (u * (f (y + s) - f y)) =
        ∑ z : ZMod p, zpow p (u * z) :=
      Equiv.sum_comp (Equiv.ofBijective _ (hf s hs)) (fun z => zpow p (u * z))
    rw [hbij, sum_zpow_mul_eq_zero p hp u hu, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ 0) hnot

private lemma pi_half_dvd_charSum (p : ℕ) [NeZero p] (hp : p.Prime) (h3 : 3 ≤ p)
    (f : ZMod p → ZMod p) (hf : IsPlanar f) (u v : ZMod p) (hu : u ≠ 0) :
    pi p ^ ((p - 1) / 2) ∣ charSum p f u v :=
  pow_pi_dvd_of_mul_conj_eq_p p hp h3 _ (charSum_mul_conj p hp f hf u v hu)

private noncomputable def interpPoly (p : ℕ) [NeZero p] (g : ZMod p → ZMod p) :
    Polynomial (ZMod p) :=
  ∑ a : ZMod p, Polynomial.C (g a) * (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1))

private lemma interpPoly_natDegree_le (p : ℕ) [NeZero p] (hp : p.Prime) (g : ZMod p → ZMod p) :
    (interpPoly p g).natDegree ≤ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
  calc
    (Polynomial.C (g a) * (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1))).natDegree
        ≤ (Polynomial.C (g a)).natDegree +
            (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1)).natDegree :=
          Polynomial.natDegree_mul_le
    _ = (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1)).natDegree := by
          rw [Polynomial.natDegree_C, zero_add]
    _ ≤ max (1 : Polynomial (ZMod p)).natDegree
            ((Polynomial.X - Polynomial.C a) ^ (p - 1)).natDegree :=
          Polynomial.natDegree_sub_le _ _
    _ ≤ p - 1 := by
          rw [Polynomial.natDegree_one, max_eq_right (Nat.zero_le _)]
          calc
            ((Polynomial.X - Polynomial.C a) ^ (p - 1)).natDegree
                ≤ (p - 1) * (Polynomial.X - Polynomial.C a).natDegree :=
              Polynomial.natDegree_pow_le
            _ = p - 1 := by rw [Polynomial.natDegree_X_sub_C, mul_one]

private lemma interpPoly_eval (p : ℕ) [NeZero p] (hp : p.Prime) (g : ZMod p → ZMod p)
    (x : ZMod p) :
    (interpPoly p g).eval x = g x := by
  have : Fact p.Prime := ⟨hp⟩
  unfold interpPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single x]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, sub_self]
    rw [zero_pow (by have := hp.one_lt; omega), sub_zero, mul_one]
  · intro a _ hne
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hne.symm), sub_self, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ x) hnot

private lemma interpPoly_unique (p : ℕ) [NeZero p] (hp : p.Prime) (P : Polynomial (ZMod p))
    (hdeg : P.natDegree ≤ p - 1) :
    P = interpPoly p (fun x => P.eval x) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  let D : Polynomial (ZMod p) := P - interpPoly p (fun x => P.eval x)
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  have hDdeg : D.natDegree ≤ p - 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le hdeg (interpPoly_natDegree_le p hp _))
  have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ D.roots := by
    intro x _
    rw [Polynomial.mem_roots hDne, Polynomial.IsRoot.def]
    simp [D, interpPoly_eval p hp]
  have hle : (Finset.univ : Finset (ZMod p)).val ≤ D.roots := by
    rw [Multiset.le_iff_count]
    intro x
    rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)]
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hsub (Finset.mem_univ x)))
  have hcard : p ≤ D.natDegree := by
    calc
      p = (Finset.univ : Finset (ZMod p)).val.card := by simp [ZMod.card]
      _ ≤ D.roots.card := Multiset.card_le_card hle
      _ ≤ D.natDegree := Polynomial.card_roots' D
  have := hp.one_lt
  omega

private lemma sum_zmod_pow_lt (p : ℕ) [NeZero p] (hp : p.Prime) (m : ℕ) (hm : m < p - 1) :
    ∑ x : ZMod p, x ^ m = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hm0 : m = 0
  · subst hm0
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      ZMod.natCast_self]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hgm_ne : g ^ m ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd) (by omega)
    have hgm_val_ne : ((g : ZMod p) ^ m) ≠ 1 := by
      intro h1
      apply hgm_ne
      ext
      simpa using h1
    have hshift : (g : ZMod p) ^ m * ∑ x : ZMod p, x ^ m = ∑ x : ZMod p, x ^ m := by
      rw [Finset.mul_sum]
      have hrew : ∀ x : ZMod p, (g : ZMod p) ^ m * x ^ m = ((g : ZMod p) * x) ^ m := by
        intro x; rw [mul_pow]
      simp_rw [hrew]
      exact Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) (fun x => x ^ m)
    have hfac : ((g : ZMod p) ^ m - 1) * ∑ x : ZMod p, x ^ m = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hgm_val_ne)

private lemma sum_zmod_pow_top (p : ℕ) [NeZero p] (hp : p.Prime) :
    ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  rw [zero_pow (by have := hp.one_lt; omega), zero_add]
  have h1 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) =
      ∑ _x ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p) :=
    Finset.sum_congr rfl fun x hx => ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
  rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  exact natCast_sub_one p hp

private lemma sum_eval_mul_pow_eq_neg_coeff (p : ℕ) [NeZero p] (hp : p.Prime)
    (P : Polynomial (ZMod p)) (hdeg : P.natDegree ≤ p - 1)
    (j : ℕ) (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) :
    ∑ x : ZMod p, P.eval x * x ^ (p - 1 - j) = -P.coeff j := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : ∀ x : ZMod p, P.eval x = ∑ r ∈ Finset.range p, P.coeff r * x ^ r := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (show P.natDegree < p by have := hp.one_lt; omega)]
  simp_rw [hP, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hmul : ∀ r ∈ Finset.range p,
      ∑ x : ZMod p, P.coeff r * x ^ r * x ^ (p - 1 - j) =
      P.coeff r * ∑ x : ZMod p, x ^ (r + (p - 1 - j)) := by
    intro r _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← pow_add]
  rw [Finset.sum_congr rfl hmul, Finset.sum_eq_single j]
  · rw [show j + (p - 1 - j) = p - 1 by omega, sum_zmod_pow_top p hp, mul_neg_one]
  · intro r hr hne
    have hrp : r < p := Finset.mem_range.mp hr
    by_cases hlt : r < j
    · rw [sum_zmod_pow_lt p hp _ (by omega), mul_zero]
    · have hgt : j < r := by omega
      have hred : ∀ x : ZMod p, x ^ (r + (p - 1 - j)) = x ^ (r - j) := by
        intro x
        rw [show r + (p - 1 - j) = (p - 1) + (r - j) by omega, pow_add]
        by_cases hx : x = 0
        · subst hx
          rw [zero_pow (by have := hp.one_lt; omega), zero_pow (by omega), zero_mul]
        · rw [ZMod.pow_card_sub_one_eq_one hx, one_mul]
      simp_rw [hred]
      rw [sum_zmod_pow_lt p hp (r - j) (by omega), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma planar_pow_coeff_eq_zero (p : ℕ) [NeZero p] (hp : p.Prime) (h3 : 3 ≤ p)
    (f : ZMod p → ZMod p) (hf : IsPlanar f)
    (e j : ℕ) (he1 : 1 ≤ e) (hep : e ≤ p - 2)
    (hj1 : 1 ≤ j) (hjp : j ≤ p - 1) (hgt : e + (p - 1) / 2 < j) :
    (interpPoly p (fun x => f x ^ e)).coeff j = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have := isDomain_cycRing p hp
  have hodd : (p - 1) % 2 = 0 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · omega
  have heven : Even (p - 1) := Nat.even_iff.mpr hodd
  let k : ℕ := p - 1 - e
  have hk1 : 1 ≤ k := by omega
  have hkp : k ≤ p - 2 := by omega
  let W : CycRing p :=
    ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
      (Nat.choose u k : CycRing p) * (Nat.choose v j : CycRing p) *
        charSum p f (u : ZMod p) (v : ZMod p)
  -- Way 2: every nonzero term (u ≥ 1) is divisible by π^((p - 1) / 2)
  have hW_dvd : pi p ^ ((p - 1) / 2) ∣ W := by
    refine Finset.dvd_sum fun u hu => Finset.dvd_sum fun v _ => ?_
    by_cases hu0 : u = 0
    · subst hu0
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
      simp
    · have hu_ne : (u : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp h0
        have hlt := Finset.mem_range.mp hu
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hdvd) (by omega)
      exact dvd_mul_of_dvd_right (pi_half_dvd_charSum p hp h3 f hf (u : ZMod p) (v : ZMod p) hu_ne) _
  -- Way 1: swap sums to ∑ x, binomSum k (f x) * binomSum j (-x)
  have hW_swap : W = ∑ x : ZMod p, binomSum p k (f x) * binomSum p j (-x) := by
    dsimp only [W, charSum, binomSum]
    have hinner : ∀ u ∈ Finset.range p, ∀ v ∈ Finset.range p,
        (Nat.choose u k : CycRing p) * (Nat.choose v j : CycRing p) *
          (∑ x : ZMod p, zpow p ((u : ZMod p) * f x - (v : ZMod p) * x)) =
        ∑ x : ZMod p,
          ((Nat.choose u k : CycRing p) * zpow p ((u : ZMod p) * f x)) *
            ((Nat.choose v j : CycRing p) * zpow p ((v : ZMod p) * (-x))) := by
      intro u _ v _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hzp : zpow p ((u : ZMod p) * f x - (v : ZMod p) * x) =
          zpow p ((u : ZMod p) * f x) * zpow p ((v : ZMod p) * (-x)) := by
        rw [← zpow_add p hp]
        congr 1
        ring
      rw [hzp]
      ring
    calc
      ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
          (Nat.choose u k : CycRing p) * (Nat.choose v j : CycRing p) *
            (∑ x : ZMod p, zpow p ((u : ZMod p) * f x - (v : ZMod p) * x))
          = ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p, ∑ x : ZMod p,
              ((Nat.choose u k : CycRing p) * zpow p ((u : ZMod p) * f x)) *
                ((Nat.choose v j : CycRing p) * zpow p ((v : ZMod p) * (-x))) := by
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
              hinner u hu v hv
      _ = ∑ u ∈ Finset.range p, ∑ x : ZMod p, ∑ v ∈ Finset.range p,
              ((Nat.choose u k : CycRing p) * zpow p ((u : ZMod p) * f x)) *
                ((Nat.choose v j : CycRing p) * zpow p ((v : ZMod p) * (-x))) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p,
              ((Nat.choose u k : CycRing p) * zpow p ((u : ZMod p) * f x)) *
                ((Nat.choose v j : CycRing p) * zpow p ((v : ZMod p) * (-x))) := Finset.sum_comm
      _ = ∑ x : ZMod p,
            (∑ u ∈ Finset.range p, (Nat.choose u k : CycRing p) * zpow p ((u : ZMod p) * f x)) *
            (∑ v ∈ Finset.range p, (Nat.choose v j : CycRing p) * zpow p ((v : ZMod p) * (-x))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul_sum]
  -- Extract factors A x and B x for each x
  have hA : ∀ x : ZMod p, ∃ a : CycRing p,
      binomSum p k (f x) = pi p ^ e * a ∧ evalMod p hp a = (-1 : ZMod p) ^ k * f x ^ e := by
    intro x
    obtain ⟨a, ha1, ha2⟩ := binomSum_factor p hp h3 k hk1 hkp (f x)
    refine ⟨a, ?_, ?_⟩
    · rwa [show p - 1 - k = e by omega] at ha1
    · rwa [show p - 1 - k = e by omega] at ha2
  have hB : ∀ x : ZMod p, ∃ b : CycRing p,
      binomSum p j (-x) = pi p ^ (p - 1 - j) * b ∧ evalMod p hp b = x ^ (p - 1 - j) := by
    intro x
    by_cases hjtop : j = p - 1
    · subst hjtop
      refine ⟨binomSum p (p - 1) (-x), by simp, ?_⟩
      simpa using binomSum_top p hp (-x)
    · obtain ⟨b, hb1, hb2⟩ := binomSum_factor p hp h3 j hj1 (by omega) (-x)
      refine ⟨b, hb1, ?_⟩
      rw [hb2, show (-x : ZMod p) = (-1) * x by ring, mul_pow, ← mul_assoc, ← pow_add,
        show j + (p - 1 - j) = p - 1 by omega, heven.neg_one_pow, one_mul]
  choose A hA1 hA2 using hA
  choose B hB1 hB2 using hB
  let C : CycRing p := ∑ x : ZMod p, A x * B x
  have hW_eq : W = pi p ^ (e + (p - 1 - j)) * C := by
    rw [hW_swap]
    dsimp only [C]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hA1 x, hB1 x, pow_add]
    ring
  have hpi_dvd_C : pi p ∣ C := by
    obtain ⟨q, hq⟩ := hW_dvd
    rw [hW_eq] at hq
    have hsplit : (p - 1) / 2 = (e + (p - 1 - j)) + ((p - 1) / 2 - (e + (p - 1 - j))) := by
      omega
    conv_rhs at hq => rw [hsplit, pow_add, mul_assoc]
    have hCeq : C = pi p ^ ((p - 1) / 2 - (e + (p - 1 - j))) * q :=
      mul_left_cancel₀ (pow_ne_zero _ (pi_ne_zero p hp h3)) hq
    have hrem : 1 ≤ (p - 1) / 2 - (e + (p - 1 - j)) := by omega
    rw [hCeq]
    have hpow1 : pi p ^ ((p - 1) / 2 - (e + (p - 1 - j))) =
        pi p * pi p ^ ((p - 1) / 2 - (e + (p - 1 - j)) - 1) := by
      conv_lhs => rw [show (p - 1) / 2 - (e + (p - 1 - j)) =
        ((p - 1) / 2 - (e + (p - 1 - j)) - 1) + 1 by omega, pow_succ']
    rw [hpow1, mul_assoc]
    exact dvd_mul_right _ _
  have hC0 : evalMod p hp C = 0 := (pi_dvd_iff_evalMod_eq_zero p hp h3 C).mp hpi_dvd_C
  have hC_eval : evalMod p hp C =
      (-1 : ZMod p) ^ k * (-(interpPoly p (fun x => f x ^ e)).coeff j) := by
    dsimp only [C]
    rw [map_sum]
    have hterm : ∀ x : ZMod p, evalMod p hp (A x * B x) =
        (-1 : ZMod p) ^ k * ((interpPoly p (fun y => f y ^ e)).eval x * x ^ (p - 1 - j)) := by
      intro x
      rw [map_mul, hA2 x, hB2 x, interpPoly_eval p hp]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_eval_mul_pow_eq_neg_coeff p hp _ (interpPoly_natDegree_le p hp _) j hj1 hjp]
  rw [hC_eval] at hC0
  have hneg_ne : ((-1 : ZMod p) ^ k) ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
  exact neg_eq_zero.mp ((mul_eq_zero.mp hC0).resolve_left hneg_ne)

end DegreeBound

section DegreeCollapse

private lemma poly_diff_coeff_top (p : ℕ) (hp : p.Prime) (P : Polynomial (ZMod p))
    (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p) :
    (P.comp (Polynomial.X + 1) - P).natDegree = P.natDegree - 1 ∧
      (P.comp (Polynomial.X + 1) - P).coeff (P.natDegree - 1) =
        (P.natDegree : ZMod p) * P.leadingCoeff := by
  have : Fact p.Prime := ⟨hp⟩
  set d := P.natDegree
  have hPsum : P = ∑ r ∈ Finset.range (d + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r :=
    P.as_sum_range_C_mul_X_pow
  have hcomp_eq : P.comp (Polynomial.X + 1) - P =
      ∑ r ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff r) * ((Polynomial.X + 1) ^ r - Polynomial.X ^ r) := by
    conv_lhs => rw [hPsum]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hterm_coeff : ∀ r m : ℕ,
      ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ r - Polynomial.X ^ r).coeff m =
        if m < r then (Nat.choose r m : ZMod p) else 0 := by
    intro r m
    have hcoeff_add : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ r).coeff m =
        (Nat.choose r m : ZMod p) := by
      rw [add_pow, Polynomial.finsetSum_coeff]
      have hterm' : ∀ i ∈ Finset.range (r + 1),
          ((Polynomial.X : Polynomial (ZMod p)) ^ i * 1 ^ (r - i) *
            (Nat.choose r i : Polynomial (ZMod p))).coeff m =
            if i = m then (Nat.choose r i : ZMod p) else 0 := by
        intro i _
        rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        by_cases h : m = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hterm']
      by_cases hmr : m ≤ r
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero (fun i hi => by
            have := Finset.mem_range.mp hi
            simp [show i ≠ m by omega]),
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [Polynomial.coeff_sub, hcoeff_add, Polynomial.coeff_X_pow]
    by_cases hlt : m < r
    · simp [hlt, show m ≠ r by omega]
    · by_cases heq : m = r
      · subst heq; simp
      · have hgt : r < m := by omega
        simp [hlt, heq, Nat.choose_eq_zero_of_lt hgt]
  have hQ_coeff : ∀ m : ℕ,
      (P.comp (Polynomial.X + 1) - P).coeff m =
        ∑ r ∈ Finset.range (d + 1),
          P.coeff r * (if m < r then (Nat.choose r m : ZMod p) else 0) := by
    intro m
    rw [hcomp_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_C_mul, hterm_coeff]
  have htop_coeff : (P.comp (Polynomial.X + 1) - P).coeff (d - 1) =
      (d : ZMod p) * P.leadingCoeff := by
    rw [hQ_coeff (d - 1), Finset.sum_eq_single d]
    · have hlt : d - 1 < d := by omega
      simp only [hlt, ↓reduceIte]
      rw [show Nat.choose d (d - 1) = d by
        rw [Nat.choose_symm (by omega), Nat.choose_one_right]]
      rw [mul_comm, Polynomial.leadingCoeff]
    · intro r hr hne
      have := Finset.mem_range.mp hr
      have hnotlt : ¬(d - 1 < r) := by omega
      simp [hnotlt]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have htop_ne : (P.comp (Polynomial.X + 1) - P).coeff (d - 1) ≠ 0 := by
    rw [htop_coeff]
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hPne : P ≠ 0 := by
      intro h0
      have : d = 0 := by simp [d, h0]
      omega
    exact mul_ne_zero hd_ne (Polynomial.leadingCoeff_ne_zero.mpr hPne)
  have hhi_zero : ∀ m : ℕ, d - 1 < m → (P.comp (Polynomial.X + 1) - P).coeff m = 0 := by
    intro m hm
    rw [hQ_coeff m, Finset.sum_eq_zero]
    intro r hr
    have := Finset.mem_range.mp hr
    have hnotlt : ¬(m < r) := by omega
    simp [hnotlt]
  refine ⟨le_antisymm ?_ ?_, htop_coeff⟩
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhi_zero
  · exact Polynomial.le_natDegree_of_ne_zero htop_ne

/-- The planar-function theorem over every odd prime field `F_p` (`p ≥ 3` prime):
every planar function `F_p → F_p` is a quadratic polynomial `x ↦ α x² + β x + γ` with `α ≠ 0`. -/
theorem planarFunctionsQuadratic_all_odd_prime (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    PlanarFunctionsQuadratic p := by
  have : Fact p.Prime := ⟨hp⟩
  intro f hf
  let P : Polynomial (ZMod p) := interpPoly p f
  have hPdeg_le : P.natDegree ≤ p - 1 := interpPoly_natDegree_le p hp f
  have hPeval : ∀ x : ZMod p, P.eval x = f x := interpPoly_eval p hp f
  set d := P.natDegree
  -- Step 1: d ≥ 2 (affine functions have constant differences and cannot be planar)
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d ≤ 1 := by omega
    have haff : ∀ x : ZMod p, f x = P.coeff 0 + P.coeff 1 * x := by
      intro x
      rw [← hPeval x, Polynomial.eval_eq_sum_range' (show d < 2 by omega)]
      simp [Finset.sum_range_succ]
    have hdiff : ∀ x : ZMod p, f (x + 1) - f x = P.coeff 1 := by
      intro x; rw [haff (x + 1), haff x]; ring
    have hinj := (hf 1 one_ne_zero).1
    have h01 : (0 : ZMod p) = 1 := hinj (by beta_reduce; rw [hdiff 0, hdiff 1])
    exact zero_ne_one h01
  -- Step 2: d ≤ (p + 1) / 2
  have hd_le_half : d ≤ (p + 1) / 2 := by
    by_cases hp3 : p = 3
    · subst hp3; omega
    · have h5 : 5 ≤ p := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · omega
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      by_cases hjp : j ≤ p - 1
      · have h1 := planar_pow_coeff_eq_zero p hp h3 f hf 1 j le_rfl (by omega)
          (by omega) hjp (by omega)
        simpa [P] using h1
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Step 3: d ≠ (p + 1) / 2 when p ≥ 5 (rules out d = (p + 1) / 2 via (P(X + 1) - P(X))^2)
  have hd_ne_half : p ≥ 5 → d ≠ (p + 1) / 2 := by
    intro h5 hdeq
    let Q : Polynomial (ZMod p) := P.comp (Polynomial.X + 1) - P
    have hQ := poly_diff_coeff_top p hp P (by omega) (by omega)
    have hQne : Q ≠ 0 := by
      intro h0
      have hc : Q.coeff (d - 1) = (d : ZMod p) * P.leadingCoeff := hQ.2
      rw [h0, Polynomial.coeff_zero] at hc
      have hd_ne : (d : ZMod p) ≠ 0 := by
        intro h0'
        have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0'
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hPne : P ≠ 0 := by
        intro h0'
        have : d = 0 := by simp [d, h0']
        omega
      exact mul_ne_zero hd_ne (Polynomial.leadingCoeff_ne_zero.mpr hPne) hc.symm
    have hQ2_deg : (Q ^ 2).natDegree = p - 1 := by
      rw [Polynomial.natDegree_pow, hQ.1]
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · omega
    have hQ2_ne : (Q ^ 2).coeff (p - 1) ≠ 0 := by
      rw [← hQ2_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 hQne)
    have hsum1 : ∑ x : ZMod p, (Q ^ 2).eval x = -((Q ^ 2).coeff (p - 1)) := by
      have h := sum_eval_mul_pow_eq_neg_coeff p hp (Q ^ 2) hQ2_deg.le (p - 1) (by omega) le_rfl
      simpa using h
    have hsum2 : ∑ x : ZMod p, (Q ^ 2).eval x = 0 := by
      have hev : ∀ x : ZMod p, (Q ^ 2).eval x = (f (x + 1) - f x) ^ 2 := by
        intro x
        simp only [Polynomial.eval_pow, Q, Polynomial.eval_sub, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hPeval]
      simp_rw [hev]
      have hbij : ∑ x : ZMod p, (f (x + 1) - f x) ^ 2 = ∑ y : ZMod p, y ^ 2 :=
        Equiv.sum_comp (Equiv.ofBijective _ (hf 1 one_ne_zero)) (fun y : ZMod p => y ^ 2)
      rw [hbij]
      exact sum_zmod_pow_lt p hp 2 (by omega)
    rw [hsum2] at hsum1
    exact hQ2_ne (neg_eq_zero.mp hsum1.symm)
  -- Step 4: d = 2 (for 3 ≤ d ≤ (p - 1) / 2, take e = (p - 1) / d and violate the degree bound)
  have hd_eq2 : d = 2 := by
    by_contra hne2
    have hd_ge3 : 3 ≤ d := by omega
    have h5 : 5 ≤ p := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · omega
    have hd_le : d ≤ (p - 1) / 2 := by
      have hne := hd_ne_half h5
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · omega
    let e : ℕ := (p - 1) / d
    have he2 : 2 ≤ e := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hep : e ≤ p - 2 := by
      have h1 : e * d ≤ p - 1 := Nat.div_mul_le_self (p - 1) d
      have h2 : e * 3 ≤ e * d := Nat.mul_le_mul_left e hd_ge3
      omega
    have hed_le : e * d ≤ p - 1 := Nat.div_mul_le_self (p - 1) d
    have hPne : P ≠ 0 := by
      intro h0
      have : d = 0 := by simp [d, h0]
      omega
    have hPe_deg : (P ^ e).natDegree = e * d := Polynomial.natDegree_pow P e
    have hPe_eq : interpPoly p (fun x => f x ^ e) = P ^ e := by
      symm
      have hu := interpPoly_unique p hp (P ^ e) (by rw [hPe_deg]; exact hed_le)
      have hev : (fun x : ZMod p => (P ^ e).eval x) = (fun x => f x ^ e) := by
        ext x; simp [hPeval]
      rwa [hev] at hu
    have hPe_coeff_ne : (interpPoly p (fun x => f x ^ e)).coeff (e * d) ≠ 0 := by
      rw [hPe_eq, ← hPe_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero e hPne)
    have hed_le_bound : e * d ≤ e + (p - 1) / 2 := by
      by_contra hviol
      exact hPe_coeff_ne
        (planar_pow_coeff_eq_zero p hp h3 f hf e (e * d) (by omega) hep (by nlinarith) hed_le
          (by omega))
    -- Pure arithmetic contradiction on e = (p - 1) / d, 3 ≤ d ≤ (p - 1) / 2, p odd prime
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    by_cases htop : d = (p - 1) / 2
    · have he_eq2 : e = 2 := by
        have h2 : p - 1 < 3 * d := by omega
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2)) he2
      rw [he_eq2, htop] at hed_le_bound
      omega
    · have h2d : 2 * d ≤ p - 3 := by omega
      have hp_ge9 : 9 ≤ p := by omega
      have hp_ne9 : p ≠ 9 := by
        intro h9; subst h9; exact absurd hp (by decide)
      have hp_ge11 : 11 ≤ p := by omega
      have hrem : (p - 1) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (p - 1) (by omega))
      have hde_lb : p - d ≤ d * e := by
        have hdm : d * e + (p - 1) % d = p - 1 := Nat.div_add_mod (p - 1) d
        omega
      have hmul_bound : 2 * d * (e * d - e) ≤ d * (p - 1) := by
        have h1 : 2 * (e * d - e) ≤ p - 1 := by omega
        nlinarith
      have hmul_eq : d * (e * d - e) = (d - 1) * (d * e) := by
        zify [show e ≤ e * d by nlinarith, show 1 ≤ d by omega]
        ring
      have hquad : 2 * (d - 1) * (p - d) ≤ d * (p - 1) := by
        have hstep : 2 * (d - 1) * (p - d) ≤ 2 * (d - 1) * (d * e) := by nlinarith
        linarith [hmul_bound, hmul_eq]
      zify [show 1 ≤ d by omega, show d ≤ p by omega, show 1 ≤ p by omega] at hquad
      have h1 : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_ge3
      have h2 : 2 * (d : ℤ) ≤ (p : ℤ) - 3 := by omega
      have hp11z : (11 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_ge11
      have hfac : ((d : ℤ) - 3) * ((p : ℤ) - 3 - 2 * (d : ℤ)) ≥ 0 := by nlinarith
      linarith
  -- Step 5: extract quadratic coefficients from deg P = 2
  have hPne : P ≠ 0 := by
    intro h0
    have : d = 0 := by simp [d, h0]
    omega
  refine ⟨P.coeff 2, P.coeff 1, P.coeff 0, ?_, fun x => ?_⟩
  · rw [← hd_eq2]
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne
  · rw [← hPeval x, Polynomial.eval_eq_sum_range' (show d < 3 by omega)]
    simp [Finset.sum_range_succ]
    ring

/-- Prime-field quadrangle-lift obstruction, unconditionally for every prime `p ≥ 5`:
for every `g : F_p² → F_p`, the graph `BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an
`8`-cycle. -/
theorem quadrangleLift_contains_C8_unconditional (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) :=
  quadrangleLift_contains_C8 p hp h5
    (planarFunctionsQuadratic_all_odd_prime p hp (by omega)) g

/-- Prime-field quadrangle-lift obstruction for the lift of the biaffine part
`BΓ₃(F_p; p₁l₁, p₁l₂)` of `W(p)`, unconditionally for every prime `p ≥ 5`. -/
theorem biaffineQuadrangleLift_contains_C8_unconditional (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (biaffineQuadrangleLift p g) :=
  biaffineQuadrangleLift_contains_C8 p hp h5
    (planarFunctionsQuadratic_all_odd_prime p hp (by omega)) g

end DegreeCollapse

end GeneralizedQuadrangleC8Lift
