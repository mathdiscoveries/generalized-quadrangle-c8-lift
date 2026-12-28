# No C8-Free (p_1, l_1)-Lift of the Biaffine Part of Generalized Quadrangle W(p) for Any Prime p >= 5, Plus C8-Free BGamma_4 Graphs at q in {13, 17, 19, 23, 25, 27}

Lean 4 + Mathlib formalization (21 compared theorems; zero remaining external hypotheses: all general-prime obstructions, the full odd-prime planar-function classification `planarFunctionsQuadratic_all_odd_prime`, and all six `C_8`-free witnesses are proved unconditionally in the Lean 4 kernel, while preserving the 2 legacy parameterized theorem statements for backward compatibility) packaged locally for the Palomar Registry (submission pending).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/generalized-quadrangle-c8-lift
- **Repository:** https://github.com/mathdiscoveries/generalized-quadrangle-c8-lift
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Felix Lazebnik and Ye Wang**, *"Some families of graphs, hypergraphs and digraphs defined by triangular systems of polynomial equations"* (`doi:10.37236/14054`, `https://arxiv.org/abs/2503.07915`) — Poses Problem 11 on C_8-free algebraically defined graphs BGamma_4(F_q; f_2, f_3, f_4) and records the biaffine generalized quadrangle isomorphism.
- **David Gluck**, *"A note on permutation polynomials and finite geometries"* (`doi:10.1016/0012-365X(90)90299-W`) — Classifies planar functions over prime fields F_p (p odd prime) as quadratic polynomials (proved unconditionally in this formalization by `planarFunctionsQuadratic_all_odd_prime`).
- **Yutaka Hiramine**, *"A conjecture on affine planes of prime order"* (`doi:10.1016/0097-3165(89)90060-5`) — Independent classification of planar functions over prime fields F_p (p odd prime) as quadratic polynomials (proved unconditionally in this formalization by `planarFunctionsQuadratic_all_odd_prime`).
- **Lajos Rónyai and Tamás Szőnyi**, *"Planar functions over finite fields"* (`doi:10.1007/BF02125898`) — Independent classification of planar functions over prime fields F_p (p odd prime) as quadratic polynomials (proved unconditionally in this formalization by `planarFunctionsQuadratic_all_odd_prime`).
- **Christof Beierle and Tim Beyne**, *"A degree bound for planar functions"* (*Combinatorial Theory*, `https://arxiv.org/abs/2407.04570`, 2025) — Primary PDF Sections 1–4 read. Algebraic degree bound for planar functions over finite fields whose prime-field specialization motivates the elementary cyclotomic proof in `PlanarPrime.lean`.
- **F. Lazebnik, V. A. Ustimenko, and A. J. Woldar**, *"Properties of certain families of 2k-cycle-free graphs"* (`https://doi.org/10.1006/jctb.1994.1020`, *J. Combin. Theory Ser. B* 60 (1994), no. 2, 293–298) — zbMATH review Zbl 0803.05028 read (paywalled original unread). Background girth bound for C_{2k}-extremal bipartite families.
- **M. Zieve**, *"Planar functions and perfect nonlinear monomials over finite fields"* (`https://arxiv.org/abs/1301.5004`, 2013) — Page 1 definition read (remaining pages unread). Standard definition of planar functions and prime-power exceptions.
- **Z. Füredi and M. Simonovits**, *"The history of degenerate (bipartite) extremal graph problems"* (`https://arxiv.org/abs/1306.5167`, *Bolyai Soc. Math. Stud.* 25 (2013), 169–264) — Sections 4.2, 4.5–4.6, 4.10 read. Background Conjecture 4.12 on `ex(n, C_8)` and algebraic constructions.
- **X. Cao, M. Lu, D. Wan, L.-P. Wang, and Q. Wang**, *"Linearized Wenger graphs"* (`https://arxiv.org/abs/1412.0179`, *Discrete Math.* 338 (2015), 1595–1602) — Abstract and arXiv record read (full text unread). Background linearized Wenger graphs and girth at most 8.
- **J. Verstraëte**, *"Extremal problems for cycles in graphs"* (*IMA Vol. Math. Appl.* 159 (2016), 83–116, `https://mathweb.ucsd.edu/~jverstra/cycles-survey-final-revision.pdf`) — Sections 1–4.3 read. Background survey on even-cycle Turán problems and `C_8`-free polynomial constructions.
- **L.-P. Wang, D. Wan, W. Wang, and H. Zhou**, *"On jumped Wenger graphs"* (`https://arxiv.org/abs/1702.03102`, 2017) — Abstract and arXiv record read (full text unread). Background jumped Wenger graphs and girth at most 8.
- **J. Verstraëte and J. Williford**, *"Graphs without theta subgraphs"* (`https://doi.org/10.1016/j.jctb.2018.05.003`, *J. Combin. Theory Ser. B* 134 (2019), 76–87) — Primary PDF read in full. Background theta-free polarity graphs of `D(4, q)` and Wenger graphs.
- **V. Taranchuk**, *"A simple proof for the lower bound of the girth of graphs D(n, q)"* (`https://arxiv.org/abs/2212.13096`, 2022) — Abstract and arXiv record read (full text unread). Background girth lower bound `g(D(n, q)) >= n + 4` for even `n`.
- **M. Xu, X. Cheng, and Y. Tang**, *"On the girth cycles of the bipartite graph D(k,q)"* (`https://arxiv.org/abs/2207.12752`, *Discrete Math.* 346 (2023), 113500) — Abstract and arXiv record read (full text unread). Exact girth 8 of `D(4, q)` for `q > 3` and `BGamma_3` 8-cycle families.
- **D. Conlon, E. Mulrenin, and C. Pohoata**, *"Two counterexamples to a conjecture about even cycles"* (`https://arxiv.org/abs/2603.24515`, 2026) — Sections 1, 3, 4 read. Background parallelogram avoidance argument and robustness of `C_8` in parallel-line incidence graphs.
- **D. Conlon**, *"Graphs with few paths of prescribed length between any two vertices"* (`https://arxiv.org/abs/1411.0856`, 2014) — Abstract and arXiv record screened (full text unread). Background random-algebraic theta-free constructions.
- **B. Bukh and M. Tait**, *"Turán numbers of theta graphs"* (`https://arxiv.org/abs/1804.10014`, 2018) — Abstract and arXiv record screened (full text unread). Background Turán numbers of odd-path theta graphs.
- **M. Xu, X. Cheng, and Y. Tang**, *"On the characterization of some algebraically defined bipartite graphs of girth eight"* (`https://arxiv.org/abs/1912.04592`, *Discrete Appl. Math.* 2021) — Abstract and arXiv record screened (full text unread). Background `BGamma_3` girth-8 characterization.
- **M. Xu, X. Cheng, and Y. Tang**, *"Girth of the algebraic bipartite graph D(k,q)"* (`https://arxiv.org/abs/2209.01896`, *Finite Fields Appl.* 92 (2023)) — Abstract and arXiv record screened (full text unread). Background girth formulas for `D(k, q)`.
- **D. Conlon, E. Mulrenin, and C. Pohoata**, *"Even cycles in graphs avoiding longer even cycles"* (`https://arxiv.org/abs/2501.13036`, 2025, withdrawn; superseded by `arXiv:2603.24515`) — Abstract/record screened.
- **Zhang, X. Cheng, Y. Tang, and M. Xu**, *"On the algebraic bipartite graphs D(4s,q)"* (`https://arxiv.org/abs/2611.16470`, 2026) — Abstract and arXiv record screened (full text unread). Background girth-cycle characterization for `D(4s, q)`.
- **S. Adriaensen, J. Bamberg, and J. Williford**, *"On configurations that are nearly generalised polygons"* (`https://arxiv.org/abs/2611.17855`, 2026) — Abstract and arXiv record screened (full text unread). Background nearly generalized polygons.
- **G. Exoo, J. Goedgebeur, J. Jooken, S. Stubbe, and J. Van den Eede**, *"New small regular graphs of given girth: the cage problem and beyond"* (`doi:10.37236/14834`, *Electron. J. Combin.* 2026) — Abstract/record screened (full text unread). Background small-degree cage bounds.
- David Conlon, "Extremal numbers of cycles revisited" ([arXiv:2011.11064](https://arxiv.org/abs/2011.11064)).
- Fuyuan Yang, Qiang Sun, Chao Zhang, "The edge-girth-regularity of Wenger graphs" ([arXiv:2311.04401](https://arxiv.org/abs/2311.04401)).
- Lujia Wang, Xiaowei Yu, "Balanced even cycles in signed graphs:Turán bounds, double covers, and parity obstructions" ([arXiv:2609.10975](https://arxiv.org/abs/2609.10975)).
- **Felix Lazebnik, Vasiliy A. Ustimenko, Andrew J. Woldar**, *"Polarities and 2k-cycle-free graphs"* ([doi:10.1016/s0012-365x(99)90107-3](https://doi.org/10.1016/s0012-365x(99)90107-3))
- Fuyuan Yang, Hongyan Cai, Chao Zhang, Qiang Sun, "Counting Girth Cycles in the Graphs D(4, q)" ([doi:10.3390/axioms15080626](https://doi.org/10.3390/axioms15080626)).
- Alex M. Kodess, Brian G. Kronenthal, Tony W.H. Wong, "On the Girth of Three-Dimensional Algebraically Defined Graphs with Multiplicatively Separable Functions" ([doi:10.37236/9749](https://doi.org/10.37236/9749)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review will be performed through the Palomar submission pipeline once submitted (submission pending).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
