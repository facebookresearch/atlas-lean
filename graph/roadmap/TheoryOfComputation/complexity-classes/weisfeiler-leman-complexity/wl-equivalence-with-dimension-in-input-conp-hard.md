# Weisfeiler–Leman equivalence with the dimension in the input is coNP-hard

The problem of deciding, given finite simple uncolored graphs $G$ and $H$ and a natural number $k\ge1$, whether $G$ and $H$ are [Weisfeiler–Leman equivalent](equivalent.md) in dimension $k$ is [coNP](../the-classes-p-np-and-conp/co-np.md)-hard under [polynomial-time many-one reductions](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md): every decision problem in coNP has a polynomial-time many-one reduction to it. In dimension $1$ the equivalence compares color refinement from uniform initial colors, and in dimension $k\ge2$ it compares the histograms of $k$-tuple colors at every round, as on the linked page.

## Depends on

- [Finite simple graphs on `Fin n`](graph.md)
- [Weisfeiler–Leman equivalence](equivalent.md)
- [The class coNP](../the-classes-p-np-and-conp/co-np.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [TREEWIDTH ON CUBIC GRAPHS is NP-complete](../../np-completeness/graph-coloring-and-partitioning/width-parameters-linear-layouts-and-grid-embeddings/treewidth/treewidth-cubic-np-complete.md): the reduction starts from deciding whether a graph of bounded maximum degree has treewidth at most $k$, which is NP-complete: Seppelt uses graphs of maximum degree at most $9$, made connected with maximum degree at most $10$, and Lichter, Raßmann and Schweitzer use cubic graphs.
- [Even and odd CFI graphs of a base graph](conp-hardness-reduction/even-and-odd-cfi-graphs.md)
- [CFI graphs are equivalent exactly when the base graph has large treewidth](conp-hardness-reduction/cfi-graphs-equivalent-iff-treewidth-large.md)
- [CFI graphs of a bounded-degree base graph have polynomial size](conp-hardness-reduction/cfi-graphs-have-polynomial-size.md)

## Remarks

The source's claims beyond the statement above. Lichter, Raßmann and Schweitzer, Theorem 19 (Section 5, p. 13:13): "The problem of deciding, for a given pair of graphs $G$ and $H$ and a natural number $k\geq 1$, whether $G\equiv_{k\text{-}\mathrm{WL}}H$ is co-NP-hard, both over uncolored simple graphs, and over simple graphs with $4$-bounded abelian color classes."

## Sources

- T. Seppelt, "An Algorithmic Meta Theorem for Homomorphism Indistinguishability", 49th International Symposium on Mathematical Foundations of Computer Science (MFCS 2024), LIPIcs 306 (2024), 82:1–82:19, Theorem 5 (Section 1, p. 82:3; proof in Section 8, pp. 82:14–82:15), <https://doi.org/10.4230/LIPIcs.MFCS.2024.82>. Seppelt states the theorem for "given graphs $G$ and $H$ and an integer $k \in \mathbb{N}$", with all graphs finite, undirected and without multiple edges or loops (Section 2).
- M. Lichter, S. Raßmann and P. Schweitzer, "Computational Complexity of the Weisfeiler-Leman Dimension", 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs 326 (2025), 13:1–13:22, Theorem 19 (Section 5, p. 13:13), with $k$-WL and $k$-WL equivalence defined in Section 2, <https://doi.org/10.4230/LIPIcs.CSL.2025.13>.
