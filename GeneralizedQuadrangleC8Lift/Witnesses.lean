/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GeneralizedQuadrangleC8Lift.TwinBlowup

/-!
# Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` graphs at `q ∈ {13, 17, 19, 23, 25, 27}`

Using `twinBlowup_not_contains_C8`, we verify six explicit `C₈`-free `(p₁, l₁)`-only graphs
`BΓ₄(F_q; p₁ · u(c l₁), p₁ · v(c l₁), p₁² · u(c l₁))` at `q = 13, 17, 19, 23, 25, 27`,
refuting the conjecture that every `(p₁, l₁)`-only `BΓ₄(F_q)` with `q ≥ 13` contains an
`8`-cycle.

* `exists_c8_free_plOnly_13`, `exists_c8_free_plOnly_17`, `exists_c8_free_plOnly_19`,
  `exists_c8_free_plOnly_23`: prime fields `ZMod q` with `m = ⌈q/3⌉ ∈ {5, 6, 7, 8}` line
  classes.
* `exists_c8_free_plOnly_25`, `exists_c8_free_plOnly_27`: prime-power fields of order `25`
  and `27`, constructed via explicit models `F25 = F₅[t]/(t² + t + 1)` and
  `F27 = F₃[t]/(t³ + 2t² + 1)` (`m = 9` line classes) and transported to any finite field of
  the corresponding cardinality via `FiniteField.ringEquivOfCardEq`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

open SimpleGraph

/-! ### Prime-field class and slot maps -/

/-- Class index `b ↦ ⌊b.val / 3⌋` on `ZMod q` when `q ≤ 3m`. -/
def zmodClass (q m : ℕ) [NeZero q] (hq : q ≤ 3 * m) (b : ZMod q) : Fin m :=
  ⟨b.val / 3, by have := b.val_lt; omega⟩

/-- Fibre slot `b ↦ b.val % 3` on `ZMod q`. -/
def zmodPos (q : ℕ) (b : ZMod q) : Fin 3 :=
  ⟨b.val % 3, Nat.mod_lt _ (by decide)⟩

theorem zmodClass_pos_inj (q m : ℕ) [NeZero q] (hq : q ≤ 3 * m) (b b' : ZMod q)
    (hc : zmodClass q m hq b = zmodClass q m hq b') (hp : zmodPos q b = zmodPos q b') :
    b = b' := by
  have hd : b.val / 3 = b'.val / 3 := congrArg Fin.val hc
  have hm : b.val % 3 = b'.val % 3 := congrArg Fin.val hp
  exact ZMod.val_injective q (by omega)

/-! ### Witness at `q = 13` (`m = 5`) -/

def u13 (i : Fin 5) : ZMod 13 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 9 | 3 => 2 | _ => 7

def v13 (i : Fin 5) : ZMod 13 :=
  match i.val with
  | 0 => 0 | 1 => 0 | 2 => 4 | 3 => 1 | _ => 4

theorem u13_inj : ∀ i j : Fin 5, i < j → u13 i ≠ u13 j := by decide +kernel
theorem det3_13 : ∀ i j k : Fin 5, i < j → j < k → det3 u13 v13 i j k ≠ 0 := by decide +kernel
theorem q4Form_13 : ∀ a b c d : Fin 5, a < b → b < c → c < d →
    q4Form u13 v13 a b c d ≠ 0 ∧ q4Form u13 v13 a b d c ≠ 0 ∧ q4Form u13 v13 a c b d ≠ 0 := by
  decide +kernel

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 13`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₁₃`. -/
theorem exists_c8_free_plOnly_13 :
    ∃ f₂ f₃ f₄ : ZMod 13 → ZMod 13 → ZMod 13,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  have h2 : (2 : ZMod 13) ≠ 0 := by decide
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact ⟨fun p₁ l₁ => p₁ * u13 (zmodClass 13 5 (by decide) l₁),
    fun p₁ l₁ => p₁ * v13 (zmodClass 13 5 (by decide) l₁),
    fun p₁ l₁ => p₁ ^ 2 * u13 (zmodClass 13 5 (by decide) l₁),
    twinBlowup_not_contains_C8 h2 (zmodClass 13 5 (by decide)) (zmodPos 13)
      (zmodClass_pos_inj 13 5 (by decide)) u13 v13 u13_inj det3_13 q4Form_13⟩

/-! ### Witness at `q = 17` (`m = 6`) -/

def u17 (i : Fin 6) : ZMod 17 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 15 | 3 => 11 | 4 => 8 | _ => 7

def v17 (i : Fin 6) : ZMod 17 :=
  match i.val with
  | 0 => 0 | 1 => 0 | 2 => 11 | 3 => 5 | 4 => 3 | _ => 7

theorem u17_inj : ∀ i j : Fin 6, i < j → u17 i ≠ u17 j := by decide +kernel
theorem det3_17 : ∀ i j k : Fin 6, i < j → j < k → det3 u17 v17 i j k ≠ 0 := by decide +kernel
theorem q4Form_17 : ∀ a b c d : Fin 6, a < b → b < c → c < d →
    q4Form u17 v17 a b c d ≠ 0 ∧ q4Form u17 v17 a b d c ≠ 0 ∧ q4Form u17 v17 a c b d ≠ 0 := by
  decide +kernel

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 17`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₁₇`. -/
theorem exists_c8_free_plOnly_17 :
    ∃ f₂ f₃ f₄ : ZMod 17 → ZMod 17 → ZMod 17,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  have h2 : (2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact ⟨fun p₁ l₁ => p₁ * u17 (zmodClass 17 6 (by decide) l₁),
    fun p₁ l₁ => p₁ * v17 (zmodClass 17 6 (by decide) l₁),
    fun p₁ l₁ => p₁ ^ 2 * u17 (zmodClass 17 6 (by decide) l₁),
    twinBlowup_not_contains_C8 h2 (zmodClass 17 6 (by decide)) (zmodPos 17)
      (zmodClass_pos_inj 17 6 (by decide)) u17 v17 u17_inj det3_17 q4Form_17⟩

/-! ### Witness at `q = 19` (`m = 7`) -/

def u19 (i : Fin 7) : ZMod 19 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 11 | 3 => 10 | 4 => 2 | 5 => 5 | _ => 17

def v19 (i : Fin 7) : ZMod 19 :=
  match i.val with
  | 0 => 0 | 1 => 0 | 2 => 13 | 3 => 1 | 4 => 3 | 5 => 15 | _ => 5

theorem u19_inj : ∀ i j : Fin 7, i < j → u19 i ≠ u19 j := by decide +kernel
theorem det3_19 : ∀ i j k : Fin 7, i < j → j < k → det3 u19 v19 i j k ≠ 0 := by decide +kernel
theorem q4Form_19 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    q4Form u19 v19 a b c d ≠ 0 ∧ q4Form u19 v19 a b d c ≠ 0 ∧ q4Form u19 v19 a c b d ≠ 0 := by
  decide +kernel

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 19`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₁₉`. -/
theorem exists_c8_free_plOnly_19 :
    ∃ f₂ f₃ f₄ : ZMod 19 → ZMod 19 → ZMod 19,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  have h2 : (2 : ZMod 19) ≠ 0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact ⟨fun p₁ l₁ => p₁ * u19 (zmodClass 19 7 (by decide) l₁),
    fun p₁ l₁ => p₁ * v19 (zmodClass 19 7 (by decide) l₁),
    fun p₁ l₁ => p₁ ^ 2 * u19 (zmodClass 19 7 (by decide) l₁),
    twinBlowup_not_contains_C8 h2 (zmodClass 19 7 (by decide)) (zmodPos 19)
      (zmodClass_pos_inj 19 7 (by decide)) u19 v19 u19_inj det3_19 q4Form_19⟩

/-! ### Witness at `q = 23` (`m = 8`) -/

def u23 (i : Fin 8) : ZMod 23 :=
  match i.val with
  | 0 => 0 | 1 => 1 | 2 => 16 | 3 => 21 | 4 => 2 | 5 => 20 | 6 => 11 | _ => 17

def v23 (i : Fin 8) : ZMod 23 :=
  match i.val with
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 15 | 4 => 5 | 5 => 22 | 6 => 22 | _ => 9

theorem u23_inj : ∀ i j : Fin 8, i < j → u23 i ≠ u23 j := by decide +kernel
theorem det3_23 : ∀ i j k : Fin 8, i < j → j < k → det3 u23 v23 i j k ≠ 0 := by decide +kernel
theorem q4Form_23 : ∀ a b c d : Fin 8, a < b → b < c → c < d →
    q4Form u23 v23 a b c d ≠ 0 ∧ q4Form u23 v23 a b d c ≠ 0 ∧ q4Form u23 v23 a c b d ≠ 0 := by
  decide +kernel

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 23`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₂₃`. -/
theorem exists_c8_free_plOnly_23 :
    ∃ f₂ f₃ f₄ : ZMod 23 → ZMod 23 → ZMod 23,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  have h2 : (2 : ZMod 23) ≠ 0 := by decide
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact ⟨fun p₁ l₁ => p₁ * u23 (zmodClass 23 8 (by decide) l₁),
    fun p₁ l₁ => p₁ * v23 (zmodClass 23 8 (by decide) l₁),
    fun p₁ l₁ => p₁ ^ 2 * u23 (zmodClass 23 8 (by decide) l₁),
    twinBlowup_not_contains_C8 h2 (zmodClass 23 8 (by decide)) (zmodPos 23)
      (zmodClass_pos_inj 23 8 (by decide)) u23 v23 u23_inj det3_23 q4Form_23⟩

/-! ### Explicit finite field `F₂₅ = F₅[t]/(t² + t + 1)` and witness at `q = 25` (`m = 9`) -/

/-- Explicit model of `F₂₅ = F₅[t]/(t² + t + 1)`, with `⟨c0, c1⟩` representing `c0 + c1 · t`
and `t² = -t - 1`. -/
@[ext]
structure F25 where
  c0 : ZMod 5
  c1 : ZMod 5
  deriving DecidableEq

namespace F25

instance : Zero F25 := ⟨⟨0, 0⟩⟩
instance : One F25 := ⟨⟨1, 0⟩⟩
instance : Add F25 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Neg F25 := ⟨fun x => ⟨-x.c0, -x.c1⟩⟩
instance : Mul F25 :=
  ⟨fun x y => ⟨x.c0 * y.c0 - x.c1 * y.c1, x.c0 * y.c1 + x.c1 * y.c0 - x.c1 * y.c1⟩⟩

@[simp] theorem zero_c0 : (0 : F25).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : F25).c1 = 0 := rfl
@[simp] theorem one_c0 : (1 : F25).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : F25).c1 = 0 := rfl
@[simp] theorem add_c0 (x y : F25) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : F25) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem neg_c0 (x : F25) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : F25) : (-x).c1 = -x.c1 := rfl
@[simp] theorem mul_c0 (x y : F25) : (x * y).c0 = x.c0 * y.c0 - x.c1 * y.c1 := rfl
@[simp] theorem mul_c1 (x y : F25) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - x.c1 * y.c1 := rfl

/-- Inversion by `x²³` on nonzero elements of `F₂₅`, extended by `0²³ = 0`. -/
def inv (x : F25) : F25 :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  x * x2 * x4 * x16

instance : Inv F25 := ⟨F25.inv⟩

theorem mul_inv_cancel_aux : ∀ a b : ZMod 5, (⟨a, b⟩ : F25) ≠ 0 →
    (⟨a, b⟩ : F25) * (⟨a, b⟩ : F25)⁻¹ = 1 := by
  decide +kernel

theorem mul_inv_cancel (x : F25) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  cases x
  exact mul_inv_cancel_aux _ _ hx

theorem inv_zero : (0 : F25)⁻¹ = 0 := by decide

instance : Field F25 :=
  Field.ofMinimalAxioms F25
    (fun a b c => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp)
    (fun a => by ext <;> simp)
    (fun a b c => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp)
    F25.mul_inv_cancel
    F25.inv_zero
    (fun a b c => by ext <;> simp <;> ring)
    ⟨0, 1, by decide⟩

def equivProd : F25 ≃ ZMod 5 × ZMod 5 where
  toFun x := (x.c0, x.c1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype F25 := Fintype.ofEquiv (ZMod 5 × ZMod 5) equivProd.symm

theorem card_eq : Fintype.card F25 = 25 :=
  (Fintype.card_congr equivProd).trans (by simp only [Fintype.card_prod, ZMod.card])

def code (x : F25) : ℕ := x.c0.val + 5 * x.c1.val

theorem code_lt (x : F25) : code x < 25 := by
  have h0 := x.c0.val_lt
  have h1 := x.c1.val_lt
  unfold code; omega

theorem code_inj {x y : F25} (h : code x = code y) : x = y := by
  have hx0 := x.c0.val_lt
  have hy0 := y.c0.val_lt
  unfold code at h
  have h0 : x.c0.val = y.c0.val := by omega
  have h1 : x.c1.val = y.c1.val := by omega
  exact F25.ext (ZMod.val_injective 5 h0) (ZMod.val_injective 5 h1)

def cls (x : F25) : Fin 9 := ⟨code x / 3, by have := code_lt x; omega⟩
def pos (x : F25) : Fin 3 := ⟨code x % 3, Nat.mod_lt _ (by decide)⟩

theorem cls_pos_inj (x y : F25) (hc : cls x = cls y) (hp : pos x = pos y) : x = y := by
  have hd : code x / 3 = code y / 3 := congrArg Fin.val hc
  have hm : code x % 3 = code y % 3 := congrArg Fin.val hp
  exact code_inj (by omega)

def u25 (i : Fin 9) : F25 :=
  match i.val with
  | 0 => ⟨0, 0⟩ | 1 => ⟨1, 0⟩ | 2 => ⟨4, 0⟩ | 3 => ⟨0, 3⟩ | 4 => ⟨3, 0⟩
  | 5 => ⟨1, 4⟩ | 6 => ⟨2, 2⟩ | 7 => ⟨4, 3⟩ | _ => ⟨2, 1⟩

def v25 (i : Fin 9) : F25 :=
  match i.val with
  | 0 => ⟨0, 0⟩ | 1 => ⟨0, 0⟩ | 2 => ⟨2, 0⟩ | 3 => ⟨1, 4⟩ | 4 => ⟨4, 1⟩
  | 5 => ⟨4, 4⟩ | 6 => ⟨2, 4⟩ | 7 => ⟨4, 1⟩ | _ => ⟨2, 3⟩

theorem u25_inj : ∀ i j : Fin 9, i < j → u25 i ≠ u25 j := by decide +kernel
theorem det3_25 : ∀ i j k : Fin 9, i < j → j < k → det3 u25 v25 i j k ≠ 0 := by decide +kernel
theorem q4Form_25 : ∀ a b c d : Fin 9, a < b → b < c → c < d →
    q4Form u25 v25 a b c d ≠ 0 ∧ q4Form u25 v25 a b d c ≠ 0 ∧ q4Form u25 v25 a c b d ≠ 0 := by
  decide +kernel

theorem two_ne_zero : (2 : F25) ≠ 0 := by
  rw [show (2 : F25) = 1 + 1 by ring]
  decide

theorem not_c8 :
    ¬ (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => p₁ * u25 (cls l₁)) (fun p₁ l₁ _ _ => p₁ * v25 (cls l₁))
        (fun p₁ l₁ _ _ _ _ => p₁ ^ 2 * u25 (cls l₁))) :=
  twinBlowup_not_contains_C8 two_ne_zero cls pos cls_pos_inj u25 v25 u25_inj det3_25 q4Form_25

end F25

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 25`: over every finite field
of order `25`, there exists a `C₈`-free `(p₁, l₁)`-only `BΓ₄`. -/
theorem exists_c8_free_plOnly_25 (F : Type) [Field F] [Fintype F] (hcard : Fintype.card F = 25) :
    ∃ f₂ f₃ f₄ : F → F → F,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  let e : F25 ≃+* F := FiniteField.ringEquivOfCardEq (F25.card_eq.trans hcard.symm)
  obtain ⟨iso⟩ := bg4Graph_iso_of_addEquiv e.toAddEquiv
    (fun p₁ l₁ => p₁ * F25.u25 (F25.cls l₁))
    (fun p₁ l₁ => p₁ * F25.v25 (F25.cls l₁))
    (fun p₁ l₁ => p₁ ^ 2 * F25.u25 (F25.cls l₁))
  exact ⟨_, _, _, fun hc8 => F25.not_c8 (hc8.trans iso.symm.isContained)⟩

/-! ### Explicit finite field `F₂₇ = F₃[t]/(t³ + 2t² + 1)` and witness at `q = 27` (`m = 9`) -/

/-- Explicit model of `F₂₇ = F₃[t]/(t³ + 2t² + 1)`, with `⟨c0, c1, c2⟩` representing
`c0 + c1 · t + c2 · t²` and `t³ = t² - 1`, `t⁴ = t² - t - 1`. -/
@[ext]
structure F27 where
  c0 : ZMod 3
  c1 : ZMod 3
  c2 : ZMod 3
  deriving DecidableEq

namespace F27

instance : Zero F27 := ⟨⟨0, 0, 0⟩⟩
instance : One F27 := ⟨⟨1, 0, 0⟩⟩
instance : Add F27 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Neg F27 := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance : Mul F27 :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0 - (x.c1 * y.c2 + x.c2 * y.c1) - x.c2 * y.c2,
     x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c2,
     x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2⟩⟩

@[simp] theorem zero_c0 : (0 : F27).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : F27).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : F27).c2 = 0 := rfl
@[simp] theorem one_c0 : (1 : F27).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : F27).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : F27).c2 = 0 := rfl
@[simp] theorem add_c0 (x y : F27) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : F27) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : F27) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem neg_c0 (x : F27) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : F27) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : F27) : (-x).c2 = -x.c2 := rfl
@[simp] theorem mul_c0 (x y : F27) :
    (x * y).c0 = x.c0 * y.c0 - (x.c1 * y.c2 + x.c2 * y.c1) - x.c2 * y.c2 := rfl
@[simp] theorem mul_c1 (x y : F27) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c2 := rfl
@[simp] theorem mul_c2 (x y : F27) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 +
      (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2 := rfl

/-- Inversion by `x²⁵` on nonzero elements of `F₂₇`, extended by `0²⁵ = 0`. -/
def inv (x : F27) : F27 :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  x * x8 * x16

instance : Inv F27 := ⟨F27.inv⟩

theorem mul_inv_cancel_aux : ∀ a b c : ZMod 3, (⟨a, b, c⟩ : F27) ≠ 0 →
    (⟨a, b, c⟩ : F27) * (⟨a, b, c⟩ : F27)⁻¹ = 1 := by
  decide +kernel

theorem mul_inv_cancel (x : F27) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  cases x
  exact mul_inv_cancel_aux _ _ _ hx

theorem inv_zero : (0 : F27)⁻¹ = 0 := by decide

instance : Field F27 :=
  Field.ofMinimalAxioms F27
    (fun a b c => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp)
    (fun a => by ext <;> simp)
    (fun a b c => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp)
    F27.mul_inv_cancel
    F27.inv_zero
    (fun a b c => by ext <;> simp <;> ring)
    ⟨0, 1, by decide⟩

def equivProd : F27 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.c0, x.c1, x.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype F27 := Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3) equivProd.symm

theorem card_eq : Fintype.card F27 = 27 :=
  (Fintype.card_congr equivProd).trans (by simp only [Fintype.card_prod, ZMod.card])

def code (x : F27) : ℕ := x.c0.val + 3 * x.c1.val + 9 * x.c2.val

theorem code_lt (x : F27) : code x < 27 := by
  have h0 := x.c0.val_lt
  have h1 := x.c1.val_lt
  have h2 := x.c2.val_lt
  unfold code; omega

theorem code_inj {x y : F27} (h : code x = code y) : x = y := by
  have hx0 := x.c0.val_lt
  have hx1 := x.c1.val_lt
  have hy0 := y.c0.val_lt
  have hy1 := y.c1.val_lt
  unfold code at h
  have h0 : x.c0.val = y.c0.val := by omega
  have h1 : x.c1.val = y.c1.val := by omega
  have h2 : x.c2.val = y.c2.val := by omega
  exact F27.ext (ZMod.val_injective 3 h0) (ZMod.val_injective 3 h1) (ZMod.val_injective 3 h2)

def cls (x : F27) : Fin 9 := ⟨code x / 3, by have := code_lt x; omega⟩
def pos (x : F27) : Fin 3 := ⟨code x % 3, Nat.mod_lt _ (by decide)⟩

theorem cls_pos_inj (x y : F27) (hc : cls x = cls y) (hp : pos x = pos y) : x = y := by
  have hd : code x / 3 = code y / 3 := congrArg Fin.val hc
  have hm : code x % 3 = code y % 3 := congrArg Fin.val hp
  exact code_inj (by omega)

def u27 (i : Fin 9) : F27 :=
  match i.val with
  | 0 => ⟨0, 0, 0⟩ | 1 => ⟨1, 0, 0⟩ | 2 => ⟨2, 1, 1⟩ | 3 => ⟨1, 2, 0⟩ | 4 => ⟨2, 0, 0⟩
  | 5 => ⟨2, 1, 2⟩ | 6 => ⟨2, 0, 2⟩ | 7 => ⟨0, 0, 1⟩ | _ => ⟨2, 1, 0⟩

def v27 (i : Fin 9) : F27 :=
  match i.val with
  | 0 => ⟨0, 0, 0⟩ | 1 => ⟨0, 0, 0⟩ | 2 => ⟨0, 0, 1⟩ | 3 => ⟨0, 0, 2⟩ | 4 => ⟨2, 0, 1⟩
  | 5 => ⟨0, 1, 1⟩ | 6 => ⟨2, 1, 2⟩ | 7 => ⟨2, 1, 1⟩ | _ => ⟨2, 2, 1⟩

theorem u27_inj : ∀ i j : Fin 9, i < j → u27 i ≠ u27 j := by decide +kernel
theorem det3_27 : ∀ i j k : Fin 9, i < j → j < k → det3 u27 v27 i j k ≠ 0 := by decide +kernel
theorem q4Form_27 : ∀ a b c d : Fin 9, a < b → b < c → c < d →
    q4Form u27 v27 a b c d ≠ 0 ∧ q4Form u27 v27 a b d c ≠ 0 ∧ q4Form u27 v27 a c b d ≠ 0 := by
  decide +kernel

theorem two_ne_zero : (2 : F27) ≠ 0 := by
  rw [show (2 : F27) = 1 + 1 by ring]
  decide

theorem not_c8 :
    ¬ (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => p₁ * u27 (cls l₁)) (fun p₁ l₁ _ _ => p₁ * v27 (cls l₁))
        (fun p₁ l₁ _ _ _ _ => p₁ ^ 2 * u27 (cls l₁))) :=
  twinBlowup_not_contains_C8 two_ne_zero cls pos cls_pos_inj u27 v27 u27_inj det3_27 q4Form_27

end F27

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 27`: over every finite field
of order `27`, there exists a `C₈`-free `(p₁, l₁)`-only `BΓ₄`. -/
theorem exists_c8_free_plOnly_27 (F : Type) [Field F] [Fintype F] (hcard : Fintype.card F = 27) :
    ∃ f₂ f₃ f₄ : F → F → F,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by
  let e : F27 ≃+* F := FiniteField.ringEquivOfCardEq (F27.card_eq.trans hcard.symm)
  obtain ⟨iso⟩ := bg4Graph_iso_of_addEquiv e.toAddEquiv
    (fun p₁ l₁ => p₁ * F27.u27 (F27.cls l₁))
    (fun p₁ l₁ => p₁ * F27.v27 (F27.cls l₁))
    (fun p₁ l₁ => p₁ ^ 2 * F27.u27 (F27.cls l₁))
  exact ⟨_, _, _, fun hc8 => F27.not_c8 (hc8.trans iso.symm.isContained)⟩

end GeneralizedQuadrangleC8Lift
