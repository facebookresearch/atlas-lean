# The bordered finite-rectangle domino problem is undecidable

No algorithm decides whether a given [bordered domino system](bordered-domino-system.md) has a solution on some nonempty finite rectangle. The input gives the matching relations and four border sets, not the dimensions of the rectangle.

## Depends on

- [Bordered domino systems](bordered-domino-system.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Lutz, Walther and Wolter state the undecidability for the four-border formulation. For the version with [Wang tiles](../wang-tiles-and-valid-tilings.md) and a single prescribed color on every outer edge, Di Stefano et al. cite Yang's rectangular tileability proof. Yang's [reduction from the Post correspondence problem to white-bordered generalized Wang tilings](pcp-reduces-to-white-bordered-generalized-wang-tilings.md) encodes an instance by generalized Wang tiles, and the generalized-to-unit-square direction of [tileability by tiles in Yang's sense and Wang tiles is linearly equivalent](tileability-by-polyominoes-and-wang-tiles-is-linearly-equivalent.md) assigns fresh interior colors intended to force the pieces to reassemble. Both pages record gaps in the printed source arguments. A further expansion should give the mapping from the prescribed-color problem to the four-border formulation.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §4, Definition 16, pp. 457–458, and the undecidability statement immediately following it on p. 458.
- F. Di Stefano, Q. Manière, M. Ortiz and M. Šimkus, “Minimal Model Reasoning in Description Logics: Don't Try This at Home!”, *Proceedings of KR 2025*, pp. 271–280, [proceedings PDF](https://proceedings.kr.org/2025/27/kr2025-0027-di-stefano-et-al.pdf). §3, p. 273, the definition of RectTile and the undecidability statement immediately after Theorem 1.
- J. Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, [DOI](https://doi.org/10.1016/j.ejc.2014.03.008). Locators in the [author manuscript arXiv:1212.3380v1](https://arxiv.org/abs/1212.3380v1): §3, Theorem 3.1 and Lemma 3.2, pp. 3–4; Appendix A, Lemma A.1, pp. 14–15.
