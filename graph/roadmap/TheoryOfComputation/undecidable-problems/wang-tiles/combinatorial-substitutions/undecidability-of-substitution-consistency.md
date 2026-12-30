# Consistency of two-dimensional combinatorial substitutions is undecidable

No algorithm decides whether a given two-dimensional combinatorial substitution is consistent, that is, whether the relative placement of the images of cells never depends on the chain of concatenation rules used to compute it.

**Theorem.** It is undecidable, given a finite alphabet $\mathcal{A}$ and a two-dimensional [combinatorial substitution](combinatorial-substitutions-and-consistency.md) $\sigma$ on $\mathcal{A}$, presented by its base patterns and its finite list of concatenation rules, whether $\sigma$ is consistent.

## Remarks

The source's claims beyond the statement above. Its proof shows that consistency is undecidable already for two-dimensional domino-to-domino substitutions, and a modified reduction, with twelve straight and bent arrows and a tile pointing at a neighbour only when its arrow runs on into the neighbour's arrow, shows that consistency is undecidable for non-overlapping substitutions as well (Remark 3.2, pp. 7–8). The source notes that its proofs adapt to higher dimensions but not to dimension one (Section 3, p. 6), and that they adapt to the weaker notion of consistency asking only that every covered pattern have a single image up to translation (Example 2.6, p. 6).

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Wang-tile ouroboros problem on ℤ² is undecidable](../domino-problem-on-groups/wang-tile-ouroboros-problem-is-undecidable.md), for Kari's theorem that the weak cycle tiling problem, whether a finite set of Wang tiles admits a valid tiling of a cycle, is undecidable.
- [The arrow substitution of a Wang tile set is consistent exactly when the set tiles no cycle](arrow-substitution-of-a-wang-tile-set.md)

## Sources

- T. Jolivet and J. Kari, "Consistency of multidimensional combinatorial substitutions", *Theoretical Computer Science* 454:178–188, 2012, doi:[10.1016/j.tcs.2012.03.050](https://doi.org/10.1016/j.tcs.2012.03.050); read in arXiv:1112.1841v2 ([arXiv](https://arxiv.org/abs/1112.1841v2)), whose numbering is used: Theorem 3.1 (Section 3.1, p. 6) with its proof (p. 7), which reduces the weak cycle tiling problem (Section 3, p. 6) to consistency; Remark 3.2 (pp. 7–8); the remarks on dimension (Section 3, p. 6) and on the weaker notion of consistency (Example 2.6, p. 6).
- J. Kari, "Infinite snake tiling problems", in *Developments in Language Theory (DLT 2002)*, Lecture Notes in Computer Science 2450, Springer, 2003, pp. 67–77, doi:[10.1007/3-540-45005-X_6](https://doi.org/10.1007/3-540-45005-X_6), for the undecidability of the weak cycle tiling problem, as cited in the paper above (not read; unverified).
