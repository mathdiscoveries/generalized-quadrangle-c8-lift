/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.NumberTheory.Wilson
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.DefEqTransformations
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.Zify

/-!
# Definitions for `generalized-quadrangle-c8-lift`

The library copy of the definitions frozen in `Challenge.lean`. Every definition here is
character-for-character the one in `Challenge.lean`, so the kernel comparator sees identical
declarations.

* `bg4Incident f₂ f₃ f₄ P L`: incidence of the algebraically defined graph
  `BΓ₄(F; f₂, f₃, f₄)` of the Lazebnik–Wang survey (DS28): the point
  `P = (p₁, p₂, p₃, p₄)` is adjacent to the line `L = [l₁, l₂, l₃, l₄]` iff
  `p₂ + l₂ = f₂(p₁, l₁)`, `p₃ + l₃ = f₃(p₁, l₁, p₂, l₂)` and
  `p₄ + l₄ = f₄(p₁, l₁, p₂, l₂, p₃, l₃)`.
* `bg4Graph f₂ f₃ f₄`: the bipartite graph on points `⊕` lines (both copies of `F⁴`).
* `quadrangleLift p g`: `BΓ₄(F_p; p₁l₁, p₁l₁², g(p₁, l₁))`.
* `biaffineQuadrangleLift p g`: `BΓ₄(F_p; p₁l₁, p₁l₂, g(p₁, l₁))`, the lift of
  `BΓ₃(F_p; p₁l₁, p₁l₂)` (the biaffine part of `W(p)`, with `p³` points and `p³` lines)
  by `p₄ + l₄ = g(p₁, l₁)`.
* `IsPlanar f`: `x ↦ f (x + s) - f x` is a bijection for every `s ≠ 0`.
* `IsQuadraticFunction f`: `f x = α x² + β x + γ` for some `α ≠ 0`.
* `PlanarFunctionsQuadratic p`: every planar function `F_p → F_p` is quadratic (the
  theorem of Gluck 1990, Rónyai–Szőnyi 1989 and Hiramine 1989 for odd primes `p`).
* `hol4`, `dP`, `dL`: four-step walk holonomy and diagonal point/line displacements for
  `(p₁, l₁)`-only `BΓ₄` graphs over a commutative ring.
* `det3`, `q4Form`: triangle determinant and four-class quadratic form for twin blow-up
  `C₈`-freeness.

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

end GeneralizedQuadrangleC8Lift
