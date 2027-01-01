# Multidimensional mean-payoff recursive games under modular strategies are undecidable

No algorithm decides whether the first player of a recursive game with multidimensional mean-payoff objectives has a modular winning strategy, already for six dimensions, three modules, no recursion and at most one exit per module.

**Theorem.** No algorithm solves the [modular winning strategy problem](weighted-recursive-game-graphs-and-modular-strategies.md) for weighted recursive game graphs with multidimensional lim-inf mean-payoff objectives. This holds already for hierarchical games, in which no module is called recursively, that have three modules, six weight dimensions and no module with two or more exits (Theorem 4 of the source).

## Remarks

The source's claims beyond the statement above. For one-dimensional mean-payoff objectives the modular winning strategy problem is NP-hard already for two modules with arbitrarily many exits (Section 4.2), and the source recalls that it is NP-complete by Chatterjee and Velner's earlier work on mean-payoff pushdown games (LICS 2012; abstract and Section 1, p. 2); the source gives a procedure whose running time is polynomial once the module count, the exit count and the largest absolute weight are fixed (Section 4.3).

## Depends on

- [Weighted recursive game graphs and modular strategies for mean-payoff objectives](weighted-recursive-game-graphs-and-modular-strategies.md)
- [Shortest-path, mean-payoff, total-payoff, energy and discounted-payoff objectives](../classical-quantitative-objectives.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reachability games over the integer plane are undecidable](reachability-games-over-the-integer-plane-are-undecidable.md)
- [The modular mean-payoff game of a reachability game has the same winner](modular-mean-payoff-game-of-a-reachability-game-has-the-same-winner.md)

## Sources

- Krishnendu Chatterjee and Yaron Velner, *Hyperplane separation technique for multidimensional mean-payoff games*, *Journal of Computer and System Sciences* 88, 2017, pp. 236–259, doi:[10.1016/j.jcss.2017.04.005](https://doi.org/10.1016/j.jcss.2017.04.005); read in arXiv:1210.3141v2 ([arXiv](https://arxiv.org/abs/1210.3141v2)), whose numbering and pages are used: Section 4, Theorem 4 and Lemmas 17 and 18 with their proofs, pp. 20–23, where Lemma 16 is stated on p. 20 and supported only by a remark on p. 21; the abstract, Section 1, p. 2, and Sections 4.2 and 4.3 for the remarks; conference version in *CONCUR 2013*, Lecture Notes in Computer Science 8052, pp. 500–515, doi:[10.1007/978-3-642-40184-8_35](https://doi.org/10.1007/978-3-642-40184-8_35).
