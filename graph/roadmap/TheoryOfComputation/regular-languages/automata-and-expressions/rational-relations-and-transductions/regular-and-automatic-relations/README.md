# Regular and automatic relations

Relations recognized by synchronous multitape automata, and undecidable questions about intersecting and separating them.

- [Regular relations](regular-relations.md)
- [A regular relation of linear bounded automaton configuration pairs](regular-lba-configuration-pairs.md)
- [Suffix intersection for regular relations is undecidable](suffix-intersection-undecidability.md)
- [Factor intersection for regular relations is undecidable](factor-intersection-undecidability.md)
- [Separability of automatic relations by k products of regular languages is undecidable](separability-of-automatic-relations-by-k-product.md)

The distinction between a contiguous factor and a scattered subsequence matters here. For a regular input relation, intersection nonemptiness with the subsequence relation is decidable, but no multiply-recursive function bounds its complexity. Restricting the input to a recognizable relation (a finite union of products of regular languages) instead makes intersection nonemptiness tractable for every fixed rational relation. In graph databases, adding either suffix or factor comparisons to extended conjunctive regular path queries makes their evaluation undecidable.

Source: P. Barceló, D. Figueira and L. Libkin, “Graph Logics with Rational Relations,” *Logical Methods in Computer Science* 9(3), paper 1 (2013), [arXiv:1304.4150v2](https://arxiv.org/abs/1304.4150v2), §5, Corollary 5.2 and Theorem 5.5; summary table in §7.
