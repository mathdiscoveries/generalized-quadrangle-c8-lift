# Blind first reading of `Challenge`

The packet contains 12 definitions and 18 theorem statements. Its canonical JSON SHA-256 is `d496925cabb9ccd922394cb40ee33c261766865f286aa0f413613c1c249f927f`. Its raw file SHA-256 is `af779840df9c1bb14bd65d0d1a598543f1dc93a1ff666a8d65c9ebee478a9d30`. Both matched the supplied digests, and each of the 18 printed statements matched its recorded SHA-256. The packet's `footguns` array is exactly `[]` (0 entries).

## Definitions

**Incidence and the two lifts.** For implicit `F : Type u_1` with `[Add F]`, put Q = F × (F × (F × F)). The coordinates of either X : Q are X.1, X.2.1, X.2.2.1, X.2.2.2, in order. Write pᵢ and lᵢ for the coordinates of P and L. The proposition `bg4Incident f₂ f₃ f₄ P L` requires all three equations

- p₂ + l₂ = f₂(p₁,l₁),
- p₃ + l₃ = f₃(p₁,l₁,p₂,l₂),
- p₄ + l₄ = f₄(p₁,l₁,p₂,l₂,p₃,l₃).

The functions are curried and F-valued. Each sum puts P first, which matters under the sole assumption of an addition operation. `bg4Graph` returns a simple graph on Q ⊕ Q. Its relation requires witnesses P,L with x = inl P, y = inr L and the displayed incidence. `SimpleGraph.fromRel` symmetrizes the relation and excludes loops. Equal tuples with opposite tags are distinct vertices.

Both `quadrangleLift p g` and `biaffineQuadrangleLift p g` specialize this graph to F = ZMod p, for every natural p and binary g : F → F → F. Both use p₁*l₁ for f₂ and g(p₁,l₁) for f₄, ignoring the last four inputs of f₄. The ordinary lift uses p₁*l₁² for f₃, ignoring p₂,l₂. The biaffine lift uses p₁*l₂, ignoring l₁,p₂.

**Planarity and quadraticity.** For implicit R : Type u_1 with [Ring R], `IsPlanar f` requires the self-map x ↦ f(x+s) − f(x) to be bijective for every nonzero s : R. For the same f : R → R, `IsQuadraticFunction f` requires some α,β,γ : R with α ≠ 0 and f(x) = α*x² + β*x + γ for every x. Coefficients multiply on the left. This is a pointwise representation, with no polynomial input or coefficient uniqueness condition. `PlanarFunctionsQuadratic : ℕ → Prop` universally quantifies f on ZMod p and makes the first predicate imply the second. The definitions include p = 0 (integers), p = 1 (the one-element ring), and p = 2. At 1 the sole function satisfies planarity vacuously and there is no nonzero α. At 2 the differences at 0 and 1 for shift 1 are equal, so the implication holds vacuously. Also x² = x in ZMod 2.

**Holonomy and displacements.** For implicit F : Type u_1 with [CommRing F] and G : F → F → F, each of the following takes the displayed F arguments in order and returns an element of F, allowing repeated arguments.

- `hol4 G a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃` sums G(a₁,b₀) − G(a₀,b₀), G(a₂,b₁) − G(a₁,b₁), G(a₃,b₂) − G(a₂,b₂), and G(a₀,b₃) − G(a₃,b₃).
- `dP G x y z u v` is (G(y,u) − G(x,u)) + (G(z,v) − G(y,v)).
- `dL G x y u v w` is (G(x,v) − G(x,u)) + (G(y,w) − G(y,v)).

**Determinant and four-index form.** For implicit F : Type u_1 with [CommRing F], implicit m : ℕ, and u,v : Fin m → F, both definitions take indices in Fin m and return elements of F. D(i,j,k) = `det3 u v i j k` is (u(j) − u(i))*(v(k) − v(i)) − (u(k) − u(i))*(v(j) − v(i)). For indices i₀,i₁,i₂,i₃, `q4Form` sets w₀ = D(i₁,i₂,i₃), w₁ = −D(i₀,i₂,i₃), w₃ = −D(i₀,i₁,i₂), and returns

w₀²*(u(i₀) − u(i₁)) + (w₀+w₁)²*(u(i₁) − u(i₂)) + w₃²*(u(i₂) − u(i₃)).

Neither definition restricts index order or repetitions. Fin 0 has no index that can be supplied.

## Theorem statements

In all groups below, containment means that there exists an injective graph homomorphism from `SimpleGraph.cycleGraph 8` into the specified graph. Extra edges on the eight image vertices are allowed. In formulas for a graph with **three binary functions**, the first function receives (p₁,l₁), the second receives (p₁,l₁,p₂,l₂) and discards p₂,l₂, and the third receives (p₁,l₁,p₂,l₂,p₃,l₃) and discards p₂,l₂,p₃,l₃. All three then evaluate at (p₁,l₁).

### Lifts and planarity (eight statements)

- `biaffineQuadrangleLift_iso` asserts, for every natural p and g : ZMod p → ZMod p → ZMod p, that the type of graph isomorphisms from the biaffine lift of g to the ordinary lift of (x,y) ↦ g(y,x) is nonempty. The transpose is on the target. There is no primality or size condition.
- `quadrangleLift_contains_C8_of_not_planar` quantifies every natural prime p, every such g and every b,b′ in ZMod p. If b ≠ b′ and h(a) = g(a,b) − g(a,b′) fails IsPlanar, the ordinary lift contains the cycle. One qualifying pair suffices. The negation acts on planarity of that particular h, so it suffices for one nonzero shift to fail bijectivity. This statement includes the small primes.
- `quadrangleLift_contains_C8_of_quadratic` quantifies every natural prime p ≥ 5 and every such g. If h is pointwise quadratic with nonzero leading coefficient for **every** ordered b ≠ b′, the ordinary lift contains the cycle. The coefficients may depend on b,b′ and must work for every a.
- `quadrangleLift_contains_C8` and `biaffineQuadrangleLift_contains_C8` each quantify p : ℕ, assume Nat.Prime p, 5 ≤ p and PlanarFunctionsQuadratic p, and then assert containment in the respective lift for every binary g on ZMod p.
- `planarFunctionsQuadratic_five` asserts the predicate at 5 outright. Every self-map on ZMod 5 satisfying all the nonzero-shift bijectivity tests has a pointwise quadratic representation with nonzero leading coefficient.
- `quadrangleLift_five_contains_C8` and `biaffineQuadrangleLift_five_contains_C8` each assert containment for every g : ZMod 5 → ZMod 5 → ZMod 5 in the named lift, without further hypotheses.

### A sufficient condition for an eight-cycle (one statement)

`c8_of_closed_walk_sep` quantifies implicit F : Type u_1 with [CommRing F], three binary F-valued functions G₂,G₃,G₄, and eight elements a₀,a₁,a₂,a₃,b₀,b₁,b₂,b₃ of F. Each G must have zero hol4 on that same ordered list. In each of the a and b lists, neighbors 0–1, 1–2, 2–3, and 3–0 must differ. Four further requirements all apply. Within each row either the inequality holds or the displayed displacement is nonzero for at least one G among G₂,G₃,G₄.

| Inequality | Alternative displacement |
|---|---|
| a₀ ≠ a₂ | dP G a₀ a₁ a₂ b₀ b₁ |
| a₁ ≠ a₃ | dP G a₁ a₂ a₃ b₁ b₂ |
| b₀ ≠ b₂ | dL G a₁ a₂ b₀ b₁ b₂ |
| b₁ ≠ b₃ | dL G a₂ a₃ b₁ b₂ b₃ |

The choice of G can vary by row. Under these hypotheses the graph with the three binary functions G₂,G₃,G₄ contains the cycle.

### Finite fields and coordinate dependence (eight statements)

- `exists_c8_free_plOnly_13`, `exists_c8_free_plOnly_17`, `exists_c8_free_plOnly_19`, and `exists_c8_free_plOnly_23` are separate existence statements. At each indicated modulus q there exist f₂,f₃,f₄ : ZMod q → ZMod q → ZMod q whose three-binary-function graph admits no injective homomorphism from the eight-cycle. Each negation is inside the three existential quantifiers.
- `exists_c8_free_plOnly_25` and `exists_c8_free_plOnly_27` quantify every explicit F : Type (universe 0) with [Field F] and [Fintype F]. Under Fintype.card F = 25 or Fintype.card F = 27 respectively, there exist f₂,f₃,f₄ : F → F → F whose three-binary-function graph excludes the cycle. The witnesses may depend on F. The numbers specify field cardinalities.
- `plOnly_contains_C8_of_ringChar_two` quantifies explicit F : Type with [Field F] and [Fintype F]. Assuming both ringChar F = 2 and 4 ≤ Fintype.card F, **every** triple f₂,f₃,f₄ : F → F → F gives containment in its three-binary-function graph.
- `wengerType_contains_C8` quantifies explicit F : Type with [Field F] and [Fintype F] of cardinality at least 4, in any characteristic. For every g₂,g₃,g₄ : F → F the graph contains the cycle when its three binary functions in order are (p₁,l₁) ↦ gᵣ(p₁)*l₁ for r = 2,3,4.

### A sufficient condition for exclusion (one statement)

`twinBlowup_not_contains_C8` quantifies implicit F : Type u_1 with [Field F] and implicit m : ℕ. The numerical premise prints as `2 ≠ 0`. Its field reading is (2 : F) ≠ 0. The printed statement elides the numeral carrier, so the packet text alone cannot independently certify that annotation. For all c : F → Fin m and pos : F → Fin 3, equality of both labels at any b,b′ : F must imply b = b′. This joint injectivity permits up to three positions per class and requires neither map to be onto. For every u,v : Fin m → F the following are premises:

- u(i) ≠ u(j) for every i < j in Fin m.
- det3 u v i j k ≠ 0 for every i < j < k in Fin m.
- For every a < b < c < d in Fin m, q4Form u v must be nonzero on each of (a,b,c,d), (a,b,d,c), and (a,c,b,d). Here the index c is local to the four-index condition.

Then the graph with binary functions p₁*u(c(l₁)), p₁*v(c(l₁)), p₁²*u(c(l₁)), in that order, excludes the eight-cycle. The coordinate-discard convention above applies. The map pos occurs only in joint injectivity. There is no explicit finiteness instance for F or lower bound on m. A strict-index premise is vacuous when Fin m has too few indices for its tuple.

## Subtraction audit

There are 19 printed binary subtractions in the definition bodies and theorem statements together. One is in [Ring R] (`IsPlanar`). Sixteen are in [CommRing F]: two each in `dP` and `dL`, five in `det3`, four in `hol4`, and three in `q4Form`. The remaining two occur in the column differences in `quadrangleLift_contains_C8_of_not_planar` and `quadrangleLift_contains_C8_of_quadratic`, one in ZMod p in each statement. The two leading minus signs on determinants in `q4Form` are unary ring negations. No occurrence subtracts natural numbers or indices.
