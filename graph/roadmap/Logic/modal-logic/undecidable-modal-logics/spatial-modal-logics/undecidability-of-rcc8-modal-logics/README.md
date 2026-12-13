# Undecidability of modal logics of RCC8 relations

The modal logic of the RCC8 relations is undecidable over every class of region structures with a domino-ready member, in particular over every class that contains a region structure of $\mathbb{R}^n$ in which all closed hyper-rectangles are regions. This covers the logics of all region structures, of the regular closed regions of all topological spaces, and of the regular closed, convex or rectangular regions of $\mathbb{R}^n$ for every $n \geq 1$, together with their substructure logics. The proof reduces the domino problem for the first quadrant of the plane to satisfiability.

- [General region structures](general-region-structures.md)
- [Every concrete region structure is a general region structure](concrete-region-structures-are-general.md)
- [Logics of substructures of region structures](substructure-logics.md)
- [Domino-ready region structures](domino-ready-region-structures.md)
- [The reduction formula of a domino system](domino-reduction-formula.md)
- [A satisfiable reduction formula gives a tiling of the quadrant](satisfiable-reduction-formula-gives-tiling.md)
- [A tiling of the quadrant makes the reduction formula satisfiable on a domino-ready structure](domino-ready-structures-satisfy-reduction-formula.md)
- [The logic of a class of region structures with a domino-ready member is undecidable](domino-ready-classes-have-undecidable-logics.md)
- [Region structures of ℝⁿ that contain all closed hyper-rectangles are domino ready](euclidean-rectangle-structures-are-domino-ready.md)
- [The logic of a class containing a region structure of ℝⁿ with all closed hyper-rectangles is undecidable](classes-with-all-rectangles-have-undecidable-logics.md)
- [RCC8 logics over all region structures, TOP and Euclidean regions, and their substructure logics, are undecidable](standard-rcc8-logics-are-undecidable.md)

The same source states that the logics $L^{\mathrm{fin}}_{\mathrm{RCC8}}(\mathcal{S})$ of the finite substructures of the structures in a class $\mathcal{S}$ of general region structures are undecidable whenever $\mathcal{S}$ contains $\mathfrak{R}(\mathbb{R}^n, \mathbb{R}^n_{\mathrm{rect}})$ for some $n \geq 1$ (Theorem 19), by a reduction of a domino problem for finite triangles. For $n = 1$ the region structures of closed intervals are interval structures, so the results apply to interval temporal logics, including substructure logics that the undecidability proofs of Halpern and Shoham do not cover.

## Sources

C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 5, pp. 12–21 (Theorem 5, Corollary 6, Definitions 7 and 9, Lemmas 8, 10 and 12, and Theorem 11), Section 7, pp. 25–26 (Theorem 19, Corollary 20 and Lemma 21), Appendix D, pp. 40–41 (the domino problem for triangles), and Section 9, p. 31 (interval temporal logics).
