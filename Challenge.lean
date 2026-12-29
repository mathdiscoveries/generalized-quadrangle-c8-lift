/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Palomar Challenge: No C8-Free (p1, l1)-Lift of the Biaffine Part of W(p) for Prime p >= 5, Plus C8-Free BGamma_4 Graphs at q in {13, 17, 19, 23, 25, 27}

Frozen definitions and 21 compared theorems for `generalized-quadrangle-c8-lift`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace GeneralizedQuadrangleC8Lift

/-- Incidence in `BΓ₄(F; f₂, f₃, f₄)`: the point `P = (p₁, p₂, p₃, p₄)` lies on the line
`L = [l₁, l₂, l₃, l₄]` iff `p₂ + l₂ = f₂(p₁, l₁)`, `p₃ + l₃ = f₃(p₁, l₁, p₂, l₂)` and
`p₄ + l₄ = f₄(p₁, l₁, p₂, l₂, p₃, l₃)`. -/
def bg4Incident {F : Type*} [Add F] (f₂ : F → F → F) (f₃ : F → F → F → F → F)
    (f₄ : F → F → F → F → F → F → F) (P L : F × F × F × F) : Prop :=
  P.2.1 + L.2.1 = f₂ P.1 L.1 ∧
    P.2.2.1 + L.2.2.1 = f₃ P.1 L.1 P.2.1 L.2.1 ∧
    P.2.2.2 + L.2.2.2 = f₄ P.1 L.1 P.2.1 L.2.1 P.2.2.1 L.2.2.1

/-- The bipartite graph `BΓ₄(F; f₂, f₃, f₄)`: its vertices are the points (`Sum.inl`) and
the lines (`Sum.inr`), both copies of `F⁴`, and a point is adjacent to a line iff they are
incident (`bg4Incident`); no two points and no two lines are adjacent. -/
def bg4Graph {F : Type*} [Add F] (f₂ : F → F → F) (f₃ : F → F → F → F → F)
    (f₄ : F → F → F → F → F → F → F) :
    SimpleGraph ((F × F × F × F) ⊕ (F × F × F × F)) :=
  SimpleGraph.fromRel fun x y =>
    ∃ P L : F × F × F × F, x = Sum.inl P ∧ y = Sum.inr L ∧ bg4Incident f₂ f₃ f₄ P L

/-- `BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))`: the lift of `BΓ₃(F_p; p₁l₁, p₁l₁²)`, the biaffine
part of the generalized quadrangle `W(p)`, by a fourth equation `p₄ + l₄ = g(p₁, l₁)`. -/
def quadrangleLift (p : ℕ) (g : ZMod p → ZMod p → ZMod p) :
    SimpleGraph ((ZMod p × ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p × ZMod p × ZMod p)) :=
  bg4Graph (fun p₁ l₁ => p₁ * l₁) (fun p₁ l₁ _ _ => p₁ * l₁ ^ 2)
    (fun p₁ l₁ _ _ _ _ => g p₁ l₁)

/-- `BΓ₄(F_p; p₁l₁, p₁l₂, g(p₁, l₁))`: the lift of `BΓ₃(F_p; p₁l₁, p₁l₂)`, the biaffine
part of the generalized quadrangle `W(p)` (with `p³` points and `p³` lines), by a fourth
equation `p₄ + l₄ = g(p₁, l₁)`. -/
def biaffineQuadrangleLift (p : ℕ) (g : ZMod p → ZMod p → ZMod p) :
    SimpleGraph ((ZMod p × ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p × ZMod p × ZMod p)) :=
  bg4Graph (fun p₁ l₁ => p₁ * l₁) (fun p₁ _ _ l₂ => p₁ * l₂)
    (fun p₁ l₁ _ _ _ _ => g p₁ l₁)

/-- A function `f : R → R` is planar if `x ↦ f (x + s) - f x` is a bijection of `R` for
every `s ≠ 0`. -/
def IsPlanar {R : Type*} [Ring R] (f : R → R) : Prop :=
  ∀ s : R, s ≠ 0 → Function.Bijective fun x => f (x + s) - f x

/-- A function `f : R → R` is quadratic (a polynomial function of degree exactly two):
`f x = α x² + β x + γ` for all `x`, with `α ≠ 0`. -/
def IsQuadraticFunction {R : Type*} [Ring R] (f : R → R) : Prop :=
  ∃ α β γ : R, α ≠ 0 ∧ ∀ x : R, f x = α * x ^ 2 + β * x + γ

/-- The planar-function theorem over `F_p` (Gluck 1990; Rónyai–Szőnyi 1989; Hiramine 1989,
stated there for odd primes `p`): every planar function `F_p → F_p` is quadratic. -/
def PlanarFunctionsQuadratic (p : ℕ) : Prop :=
  ∀ f : ZMod p → ZMod p, IsPlanar f → IsQuadraticFunction f

/-- Holonomy of the closed walk `a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃` (point first coordinates `aᵢ`,
line first coordinates `bᵢ`; the line `bᵢ` joins the points `aᵢ` and `aᵢ₊₁`) for one
coordinate function `G`: `∑ᵢ (G aᵢ₊₁ bᵢ - G aᵢ bᵢ)`. -/
def hol4 {F : Type*} [CommRing F] (G : F → F → F) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : F) : F :=
  (G a₁ b₀ - G a₀ b₀) + (G a₂ b₁ - G a₁ b₁) + (G a₃ b₂ - G a₂ b₂) + (G a₀ b₃ - G a₃ b₃)

/-- The displacement between the points `Pᵢ` and `Pᵢ₊₂` of a lifted walk through the first
coordinates `x, y, z` and the lines `u, v`, in the coordinate with function `G`. -/
def dP {F : Type*} [CommRing F] (G : F → F → F) (x y z u v : F) : F :=
  G y u - G x u + (G z v - G y v)

/-- The displacement between the lines `Lᵢ` and `Lᵢ₊₂` of a lifted walk through the points
`x, y` and the first coordinates `u, v, w`, in the coordinate with function `G`. -/
def dL {F : Type*} [CommRing F] (G : F → F → F) (x y u v w : F) : F :=
  G x v - G x u + (G y w - G y v)

/-- Twice the signed area of the triangle `(u i, v i), (u j, v j), (u k, v k)`. -/
def det3 {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F) (i j k : Fin m) : F :=
  (u j - u i) * (v k - v i) - (u k - u i) * (v j - v i)

/-- The four-class quadratic form `Q(w)` evaluated on the Cramer kernel vector
`w = (det3(1,2,3), -det3(0,2,3), det3(0,1,3), -det3(0,1,2))` of `[1; u; v]`. -/
def q4Form {F : Type*} [CommRing F] {m : ℕ} (u v : Fin m → F) (i₀ i₁ i₂ i₃ : Fin m) : F :=
  let w₀ := det3 u v i₁ i₂ i₃
  let w₁ := -(det3 u v i₀ i₂ i₃)
  let w₃ := -(det3 u v i₀ i₁ i₂)
  w₀ * w₀ * (u i₀ - u i₁) + (w₀ + w₁) * (w₀ + w₁) * (u i₁ - u i₂) +
    w₃ * w₃ * (u i₂ - u i₃)

/-- Step 1. If a column difference `a ↦ g(a, b) - g(a, b')` with `b ≠ b'` is not planar,
`BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an `8`-cycle. -/
theorem quadrangleLift_contains_C8_of_not_planar (p : ℕ) (hp : p.Prime)
    (g : ZMod p → ZMod p → ZMod p) (b b' : ZMod p) (hbb : b ≠ b')
    (hnp : ¬ IsPlanar fun a => g a b - g a b') :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) := by sorry

/-- Step 3. If every column difference `a ↦ g(a, b) - g(a, b')`, `b ≠ b'`, is a quadratic
function, `BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an `8`-cycle (`p ≥ 5` prime). -/
theorem quadrangleLift_contains_C8_of_quadratic (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (g : ZMod p → ZMod p → ZMod p)
    (hq : ∀ b b' : ZMod p, b ≠ b' → IsQuadraticFunction fun a => g a b - g a b') :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) := by sorry

/-- Prime-field quadrangle-lift obstruction: for every prime `p ≥ 5` for which the
planar-function theorem holds and every `g : F_p² → F_p`, the graph
`BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an `8`-cycle. -/
theorem quadrangleLift_contains_C8 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hGH : PlanarFunctionsQuadratic p) (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) := by sorry

/-- `BΓ₄(F_p; p₁l₁, p₁l₂, g(p₁, l₁)) ≅ BΓ₄(F_p; p₁l₁, p₁l₁², g(l₁, p₁))`. -/
theorem biaffineQuadrangleLift_iso (p : ℕ) (g : ZMod p → ZMod p → ZMod p) :
    Nonempty (SimpleGraph.Iso (biaffineQuadrangleLift p g)
      (quadrangleLift p fun x y => g y x)) := by sorry

/-- Prime-field quadrangle-lift obstruction for the lift of the biaffine part
`BΓ₃(F_p; p₁l₁, p₁l₂)` of `W(p)`. -/
theorem biaffineQuadrangleLift_contains_C8 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hGH : PlanarFunctionsQuadratic p) (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (biaffineQuadrangleLift p g) := by sorry

/-- The planar-function theorem over `F₅`: every planar function `F₅ → F₅` is quadratic. -/
theorem planarFunctionsQuadratic_five : PlanarFunctionsQuadratic 5 := by sorry

/-- Prime-field quadrangle-lift obstruction at `p = 5`, unconditionally. -/
theorem quadrangleLift_five_contains_C8 (g : ZMod 5 → ZMod 5 → ZMod 5) :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift 5 g) := by sorry

/-- Prime-field quadrangle-lift obstruction for the lift of the biaffine part of `W(5)`,
unconditionally. -/
theorem biaffineQuadrangleLift_five_contains_C8 (g : ZMod 5 → ZMod 5 → ZMod 5) :
    (SimpleGraph.cycleGraph 8).IsContained (biaffineQuadrangleLift 5 g) := by sorry

/-- Closed-walk holonomy `C₈`-containment criterion: over any commutative ring `F`, if
`a₀, a₁, a₂, a₃, b₀, b₁, b₂, b₃ : F` have vanishing holonomy in all three coordinates,
distinct consecutive point and line first coordinates, and all four diagonal pairs separated
by their first coordinate or by a nonzero displacement `dP`/`dL` in at least one of
`G₂, G₃, G₄`, then the `(p₁, l₁)`-only `BΓ₄` graph contains an `8`-cycle. -/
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
        (fun p₁ l₁ _ _ _ _ => G₄ p₁ l₁)) := by sorry

/-- Characteristic-2 `(p₁, l₁)`-only `C₈`-containment: over a finite field of characteristic `2`
with at least four elements, every `BΓ₄(F; f₂(p₁, l₁), f₃(p₁, l₁), f₄(p₁, l₁))` contains an
`8`-cycle. -/
theorem plOnly_contains_C8_of_ringChar_two (F : Type) [Field F] [Fintype F]
    (hchar : ringChar F = 2) (hcard : 4 ≤ Fintype.card F) (f₂ f₃ f₄ : F → F → F) :
    (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by sorry

/-- Generalized Wenger `C₈`-containment: over every finite field with at least four elements,
every generalized Wenger graph `BΓ₄(F; g₂(p₁) l₁, g₃(p₁) l₁, g₄(p₁) l₁)` contains an
`8`-cycle. -/
theorem wengerType_contains_C8 (F : Type) [Field F] [Fintype F] (hcard : 4 ≤ Fintype.card F)
    (g₂ g₃ g₄ : F → F) :
    (SimpleGraph.cycleGraph 8).IsContained
      (bg4Graph (fun p₁ l₁ => g₂ p₁ * l₁) (fun p₁ l₁ _ _ => g₃ p₁ * l₁)
        (fun p₁ l₁ _ _ _ _ => g₄ p₁ * l₁)) := by sorry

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
        (fun p₁ l₁ _ _ _ _ => p₁ ^ 2 * u (c l₁))) := by sorry

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 13`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₁₃`. -/
theorem exists_c8_free_plOnly_13 :
    ∃ f₂ f₃ f₄ : ZMod 13 → ZMod 13 → ZMod 13,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by sorry

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 17`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₁₇`. -/
theorem exists_c8_free_plOnly_17 :
    ∃ f₂ f₃ f₄ : ZMod 17 → ZMod 17 → ZMod 17,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by sorry

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 19`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₁₉`. -/
theorem exists_c8_free_plOnly_19 :
    ∃ f₂ f₃ f₄ : ZMod 19 → ZMod 19 → ZMod 19,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by sorry

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 23`: there exists a `C₈`-free
`(p₁, l₁)`-only `BΓ₄` over `F₂₃`. -/
theorem exists_c8_free_plOnly_23 :
    ∃ f₂ f₃ f₄ : ZMod 23 → ZMod 23 → ZMod 23,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by sorry

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 25`: over every finite field
of order `25`, there exists a `C₈`-free `(p₁, l₁)`-only `BΓ₄`. -/
theorem exists_c8_free_plOnly_25 (F : Type) [Field F] [Fintype F] (hcard : Fintype.card F = 25) :
    ∃ f₂ f₃ f₄ : F → F → F,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by sorry

/-- Explicit `C₈`-free `(p₁, l₁)`-only `BΓ₄` witness at `q = 27`: over every finite field
of order `27`, there exists a `C₈`-free `(p₁, l₁)`-only `BΓ₄`. -/
theorem exists_c8_free_plOnly_27 (F : Type) [Field F] [Fintype F] (hcard : Fintype.card F = 27) :
    ∃ f₂ f₃ f₄ : F → F → F,
      ¬ (SimpleGraph.cycleGraph 8).IsContained
        (bg4Graph f₂ (fun p₁ l₁ _ _ => f₃ p₁ l₁) (fun p₁ l₁ _ _ _ _ => f₄ p₁ l₁)) := by sorry

/-- The planar-function theorem over every odd prime field `F_p` (`p ≥ 3` prime):
every planar function `F_p → F_p` is a quadratic polynomial `x ↦ α x² + β x + γ` with `α ≠ 0`. -/
theorem planarFunctionsQuadratic_all_odd_prime (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    PlanarFunctionsQuadratic p := by sorry

/-- Prime-field quadrangle-lift obstruction, unconditionally for every prime `p ≥ 5`:
for every `g : F_p² → F_p`, the graph `BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))` contains an
`8`-cycle. -/
theorem quadrangleLift_contains_C8_unconditional (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (quadrangleLift p g) := by sorry

/-- Prime-field quadrangle-lift obstruction for the lift of the biaffine part
`BΓ₃(F_p; p₁l₁, p₁l₂)` of `W(p)`, unconditionally for every prime `p ≥ 5`. -/
theorem biaffineQuadrangleLift_contains_C8_unconditional (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (g : ZMod p → ZMod p → ZMod p) :
    (SimpleGraph.cycleGraph 8).IsContained (biaffineQuadrangleLift p g) := by sorry

end GeneralizedQuadrangleC8Lift
