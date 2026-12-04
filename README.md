# No C8-Free (p_1, l_1)-Lift of Generalized Quadrangle W(p) for Any Prime p >= 5, Plus C8-Free BGamma_4 Graphs at q in {13, 17, 19, 23, 25, 27}

Lean 4 + Mathlib formalization (18 compared theorems; 16 unconditional in the Lean 4 kernel and 2 general-prime theorems parameterized over the single atomic published classification `PlanarFunctionsQuadratic p`) packaged locally for the Palomar Registry (submission pending).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/generalized-quadrangle-c8-lift
- **Repository:** https://github.com/mathdiscoveries/generalized-quadrangle-c8-lift
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Felix Lazebnik and Ye Wang**, *"Some families of graphs, hypergraphs and digraphs defined by triangular systems of polynomial equations"* (`doi:10.37236/14054`) — Poses Problem 11 on C_8-free algebraically defined graphs BGamma_4(F_q; f_2, f_3, f_4) and records the biaffine generalized quadrangle isomorphism.
- **David Gluck**, *"A note on permutation polynomials and finite geometries"* (`doi:10.1016/0012-365X(90)90299-W`) — Classifies planar functions over prime fields F_p (p odd prime) as quadratic polynomials, entering as the explicit atomic hypothesis PlanarFunctionsQuadratic p.
- **Yutaka Hiramine**, *"A conjecture on affine planes of prime order"* (`doi:10.1016/0097-3165(89)90060-5`) — Independent classification of planar functions over prime fields F_p (p odd prime) as quadratic polynomials, supplying the external theorem parameterized as PlanarFunctionsQuadratic p.
- **Lajos Rónyai and Tamás Szőnyi**, *"Planar functions over finite fields"* (`doi:10.1007/BF02125898`) — Independent classification of planar functions over prime fields F_p (p odd prime) as quadratic polynomials, supplying the external theorem parameterized as PlanarFunctionsQuadratic p.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review will be performed through the Palomar submission pipeline once submitted (submission pending).

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
