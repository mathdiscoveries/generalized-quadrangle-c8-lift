# Claims for `generalized-quadrangle-c8-lift`

Statements formalized in `Challenge.lean` and proved in `GeneralizedQuadrangleC8Lift`.

## Definitions and Notation

* For an additive structure $F$ and functions $f_2 : F^2 \to F$, $f_3 : F^4 \to F$,
  $f_4 : F^6 \to F$, the algebraically defined bipartite graph
  $B\Gamma_4(F; f_2, f_3, f_4)$ has vertex set $F^4 \sqcup F^4$ (points
  $P = (p_1, p_2, p_3, p_4)$ and lines $L = [l_1, l_2, l_3, l_4]$), where $P$ is adjacent
  to $L$ if and only if
  $$p_2 + l_2 = f_2(p_1, l_1), \quad p_3 + l_3 = f_3(p_1, l_1, p_2, l_2), \quad
    p_4 + l_4 = f_4(p_1, l_1, p_2, l_2, p_3, l_3),$$
  and no two points and no two lines are adjacent.
* For $p \in \mathbb{N}$ and $g : \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$:
  - the quadrangle lift is $B\Gamma_4(\mathbb{Z}/p\mathbb{Z}; p_1 l_1, p_1 l_1^2, g(p_1, l_1))$;
  - the biaffine quadrangle lift is $B\Gamma_4(\mathbb{Z}/p\mathbb{Z}; p_1 l_1, p_1 l_2, g(p_1, l_1))$.
* A function $f : R \to R$ on a ring $R$ is **planar** if for every $s \neq 0$, the
  difference map $x \mapsto f(x + s) - f(x)$ is a bijection $R \to R$.
* A function $f : R \to R$ is **quadratic** if there exist $\alpha, \beta, \gamma \in R$
  with $\alpha \neq 0$ such that $f(x) = \alpha x^2 + \beta x + \gamma$ for all $x \in R$.
* `PlanarFunctionsQuadratic p` is the prime-field planar-function property: every planar
  function $\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ is quadratic. For every odd
  prime $p$, this is the published classification theorem of Gluck (1990), Hiramine (1989),
  and Rónyai–Szőnyi (1989) (not in Mathlib).
* For a commutative ring $F$ and a function $G : F^2 \to F$:
  - the four-step closed-walk holonomy is
    $\mathrm{hol}_4(G; a_0, a_1, a_2, a_3, b_0, b_1, b_2, b_3) =
      (G(a_1, b_0) - G(a_0, b_0)) + (G(a_2, b_1) - G(a_1, b_1)) +
      (G(a_3, b_2) - G(a_2, b_2)) + (G(a_0, b_3) - G(a_3, b_3))$;
  - the diagonal point displacement is
    $d_P(G; x, y, z, u, v) = (G(y, u) - G(x, u)) + (G(z, v) - G(y, v))$;
  - the diagonal line displacement is
    $d_L(G; x, y, u, v, w) = (G(x, v) - G(x, u)) + (G(y, w) - G(y, v))$.
* For a commutative ring $F$, $m \in \mathbb{N}$, and maps $u, v : \mathrm{Fin}\, m \to F$:
  - the signed triangle determinant is
    $\det_3(u, v; i, j, k) = (u_j - u_i)(v_k - v_i) - (u_k - u_i)(v_j - v_i)$;
  - the four-class quadratic form is
    $q_4(u, v; i_0, i_1, i_2, i_3) = w_0^2(u_{i_0} - u_{i_1}) + (w_0 + w_1)^2(u_{i_1} - u_{i_2}) + w_3^2(u_{i_2} - u_{i_3})$,
    where $w_0 = \det_3(u, v; i_1, i_2, i_3)$, $w_1 = -\det_3(u, v; i_0, i_2, i_3)$, and
    $w_3 = -\det_3(u, v; i_0, i_1, i_2)$.
* Containment of an $8$-cycle means a copy of `SimpleGraph.cycleGraph 8` (an injective graph
  homomorphism from $C_8$ into the graph).

## Claims

### Group C1: No $C_8$-free $(p_1, l_1)$-lift of $W(p)$ over prime fields $p \ge 5$

* **C1.step1** (`quadrangleLift_contains_C8_of_not_planar`): For every prime $p$, every
  $g : \mathbb{F}_p^2 \to \mathbb{F}_p$, and every pair $b \neq b'$ in $\mathbb{F}_p$, if
  the column difference $a \mapsto g(a, b) - g(a, b')$ is not planar, then
  $B\Gamma_4(\mathbb{F}_p; p_1 l_1, p_1 l_1^2, g(p_1, l_1))$ contains an $8$-cycle.
* **C1.step3** (`quadrangleLift_contains_C8_of_quadratic`): For every prime $p \ge 5$ and
  every $g : \mathbb{F}_p^2 \to \mathbb{F}_p$, if every column difference
  $a \mapsto g(a, b) - g(a, b')$ ($b \neq b'$) is quadratic, then
  $B\Gamma_4(\mathbb{F}_p; p_1 l_1, p_1 l_1^2, g(p_1, l_1))$ contains an $8$-cycle.
* **C1.main** (`quadrangleLift_contains_C8`, **main**): For every prime $p \ge 5$
  satisfying `PlanarFunctionsQuadratic p` and every $g : \mathbb{F}_p^2 \to \mathbb{F}_p$,
  $B\Gamma_4(\mathbb{F}_p; p_1 l_1, p_1 l_1^2, g(p_1, l_1))$ contains an $8$-cycle.
* **C1.iso** (`biaffineQuadrangleLift_iso`): For every $p \in \mathbb{N}$ and every
  $g : (\mathbb{Z}/p\mathbb{Z})^2 \to \mathbb{Z}/p\mathbb{Z}$,
  $B\Gamma_4(\mathbb{Z}/p\mathbb{Z}; p_1 l_1, p_1 l_2, g(p_1, l_1)) \cong
  B\Gamma_4(\mathbb{Z}/p\mathbb{Z}; p_1 l_1, p_1 l_1^2, g(l_1, p_1))$.
* **C1.biaffine** (`biaffineQuadrangleLift_contains_C8`, **main**): For every prime
  $p \ge 5$ satisfying `PlanarFunctionsQuadratic p` and every
  $g : \mathbb{F}_p^2 \to \mathbb{F}_p$,
  $B\Gamma_4(\mathbb{F}_p; p_1 l_1, p_1 l_2, g(p_1, l_1))$ contains an $8$-cycle.
* **C1.planar5** (`planarFunctionsQuadratic_five`): Every planar function
  $\mathbb{F}_5 \to \mathbb{F}_5$ is quadratic (`PlanarFunctionsQuadratic 5`, unconditional).
* **C1.p5** (`quadrangleLift_five_contains_C8`, **main**): At $p = 5$, unconditionally,
  for every $g : \mathbb{F}_5^2 \to \mathbb{F}_5$,
  $B\Gamma_4(\mathbb{F}_5; p_1 l_1, p_1 l_1^2, g(p_1, l_1))$ contains an $8$-cycle.
* **C1.biaffine5** (`biaffineQuadrangleLift_five_contains_C8`, **main**): At $p = 5$,
  unconditionally, for every $g : \mathbb{F}_5^2 \to \mathbb{F}_5$,
  $B\Gamma_4(\mathbb{F}_5; p_1 l_1, p_1 l_2, g(p_1, l_1))$ contains an $8$-cycle.

### Group C2: Closed-walk holonomy criterion and structured $B\Gamma_4$ families containing $C_8$

* **C2.lift** (`c8_of_closed_walk_sep`): Over any commutative ring $F$ and functions
  $G_2, G_3, G_4 : F^2 \to F$, if there exist $a_0, a_1, a_2, a_3, b_0, b_1, b_2, b_3 \in F$
  with vanishing holonomy $\mathrm{hol}_4(G_k; a_0, a_1, a_2, a_3, b_0, b_1, b_2, b_3) = 0$
  ($k = 2, 3, 4$), distinct consecutive point and line first coordinates ($a_i \neq a_{i+1}$,
  $b_i \neq b_{i+1}$ mod $4$), and each diagonal pair separated either by its first coordinate
  or by a nonzero displacement in at least one of $G_2, G_3, G_4$ ($a_0 \neq a_2$ or
  $d_P(G_k; a_0, a_1, a_2, b_0, b_1) \neq 0$; $a_1 \neq a_3$ or
  $d_P(G_k; a_1, a_2, a_3, b_1, b_2) \neq 0$; $b_0 \neq b_2$ or
  $d_L(G_k; a_1, a_2, b_0, b_1, b_2) \neq 0$; $b_1 \neq b_3$ or
  $d_L(G_k; a_2, a_3, b_1, b_2, b_3) \neq 0$), then the graph
  $B\Gamma_4(F; G_2(p_1, l_1), G_3(p_1, l_1), G_4(p_1, l_1))$ contains an $8$-cycle.
* **C2.char2** (`plOnly_contains_C8_of_ringChar_two`): For every finite field $F$ of
  characteristic $2$ with $|F| \ge 4$ and every $f_2, f_3, f_4 : F^2 \to F$, the
  $(p_1, l_1)$-only graph $B\Gamma_4(F; f_2(p_1, l_1), f_3(p_1, l_1), f_4(p_1, l_1))$
  contains an $8$-cycle.
* **C2.wenger** (`wengerType_contains_C8`): For every finite field $F$ with $|F| \ge 4$ and
  every $g_2, g_3, g_4 : F \to F$, the generalized Wenger graph
  $B\Gamma_4(F; g_2(p_1) l_1, g_3(p_1) l_1, g_4(p_1) l_1)$ contains an $8$-cycle.

### Group C3: Twin blow-up criterion and explicit $C_8$-free $(p_1, l_1)$-only $B\Gamma_4$ graphs at $q \in \{13, 17, 19, 23, 25, 27\}$

* **C3.blowup** (`twinBlowup_not_contains_C8`): For every field $F$ with $2 \neq 0$, every
  $m \in \mathbb{N}$, class map $c : F \to \mathrm{Fin}\, m$ with fibre size at most $3$
  (witnessed by $\mathrm{pos} : F \to \mathrm{Fin}\, 3$ with $b \mapsto (c(b), \mathrm{pos}(b))$
  injective), and maps $u, v : \mathrm{Fin}\, m \to F$ such that $u$ is strictly pairwise
  distinct, no three points $(u_i, v_i)$ are collinear ($\det_3(u, v; i, j, k) \neq 0$ for
  $i < j < k$), and $q_4(u, v)$ is nonzero on all three cyclic orders $(a, b, c, d)$,
  $(a, b, d, c)$, $(a, c, b, d)$ for every $a < b < c < d$, the graph
  $B\Gamma_4(F; p_1 u(c(l_1)), p_1 v(c(l_1)), p_1^2 u(c(l_1)))$ contains no $8$-cycle.
* **C3.q13** (`exists_c8_free_plOnly_13`, **main**): There exist
  $f_2, f_3, f_4 : \mathbb{F}_{13}^2 \to \mathbb{F}_{13}$ such that
  $B\Gamma_4(\mathbb{F}_{13}; f_2(p_1, l_1), f_3(p_1, l_1), f_4(p_1, l_1))$ contains no
  $8$-cycle.
* **C3.q17** (`exists_c8_free_plOnly_17`, **main**): There exist
  $f_2, f_3, f_4 : \mathbb{F}_{17}^2 \to \mathbb{F}_{17}$ such that
  $B\Gamma_4(\mathbb{F}_{17}; f_2(p_1, l_1), f_3(p_1, l_1), f_4(p_1, l_1))$ contains no
  $8$-cycle.
* **C3.q19** (`exists_c8_free_plOnly_19`, **main**): There exist
  $f_2, f_3, f_4 : \mathbb{F}_{19}^2 \to \mathbb{F}_{19}$ such that
  $B\Gamma_4(\mathbb{F}_{19}; f_2(p_1, l_1), f_3(p_1, l_1), f_4(p_1, l_1))$ contains no
  $8$-cycle.
* **C3.q23** (`exists_c8_free_plOnly_23`, **main**): There exist
  $f_2, f_3, f_4 : \mathbb{F}_{23}^2 \to \mathbb{F}_{23}$ such that
  $B\Gamma_4(\mathbb{F}_{23}; f_2(p_1, l_1), f_3(p_1, l_1), f_4(p_1, l_1))$ contains no
  $8$-cycle.
* **C3.q25** (`exists_c8_free_plOnly_25`, **main**): Over every finite field $F$ with
  $|F| = 25$, there exist $f_2, f_3, f_4 : F^2 \to F$ such that
  $B\Gamma_4(F; f_2(p_1, l_1), f_3(p_1, l_1), f_4(p_1, l_1))$ contains no $8$-cycle.
* **C3.q27** (`exists_c8_free_plOnly_27`, **main**): Over every finite field $F$ with
  $|F| = 27$, there exist $f_2, f_3, f_4 : F^2 \to F$ such that
  $B\Gamma_4(F; f_2(p_1, l_1), f_3(p_1, l_1), f_4(p_1, l_1))$ contains no $8$-cycle.

## Not Claimed

* Prime-power lifts of $W(q)$ for proper prime powers $q = p^e$ ($e \ge 2$).
* Existence or non-existence of $C_8$-free $B\Gamma_4(\mathbb{F}_q)$ for infinitely many $q$
  (DS28 Problem 11 remains open).
* General $n \neq 4$ or non-$(p_1, l_1)$-only structured $B\Gamma_n$ classes beyond the $n = 4$
  characteristic-$2$ and generalized Wenger families formalized above.
