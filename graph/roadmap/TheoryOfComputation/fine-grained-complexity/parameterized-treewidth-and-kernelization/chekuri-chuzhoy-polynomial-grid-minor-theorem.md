# Polynomial Excluded Grid Theorem (Chekuri–Chuzhoy and Chuzhoy–Tan)

Quantifying the Robertson–Seymour Grid Theorem, every finite graph of treewidth at least $O(g^9 \operatorname{polylog} g)$ contains the $g \times g$ grid as a minor (improving Chekuri–Chuzhoy's $O(g^{98} \operatorname{polylog} g)$ polynomial threshold).

## Statement

There exists a polynomial threshold function $f(g) = O(g^9 \operatorname{polylog} g)$ (proved by Chuzhoy–Tan, sharpening Chekuri–Chuzhoy's first polynomial bound $O(g^{98} \operatorname{polylog} g)$) such that for every integer $g \ge 2$, every finite graph $G$ with $\operatorname{tw}(G) \ge f(g)$ contains the $g \times g$ planar grid graph $G_{g, g}$ as a minor.

Conversely, for every $g \ge 2$, $\operatorname{tw}(G_{g, g}) = g$ (whereas $\operatorname{tw}(G_{1, 1}) = 0$), so excluding a $g \times g$ grid minor is polynomially equivalent to bounded treewidth.

## Expansion

Decompose the polynomial Excluded Grid Theorem into three components:

1. *Bramble / well-linked set duality*: pass from $\operatorname{tw}(G) \ge k$ to a well-linked vertex subset $X$ of size $\Omega(k)$ via balanced separators (Reed / Seymour–Thomas bramble duality).
2. *Path-of-sets system*: extract a path-of-sets system of width $w$ and length $\ell$ with large cross-cluster linkage via Chuzhoy's expander-routing / cut-matching game.
3. *Leaf-to-leaf linkage and wall extraction*: route disjoint paths between successive clusters to assemble a $g \times g$ wall (subdivision of the hexagonal grid), which contains the $g \times g$ grid as a minor (tightened to $O(g^9 \operatorname{polylog} g)$ by Chuzhoy–Tan).

The [path-of-sets definition](strong-path-of-sets-system.md) and [grid-extraction corollary](grid-minor-extraction-from-a-path-of-sets-system.md) specify the structure and dimensions sufficient for Chekuri–Chuzhoy’s grid-minor construction. For the sharper bound, the [hairy-system theorem](hairy-path-of-sets-systems-from-large-treewidth.md) supplies the input structure, and the [crossbar dichotomy](crossbar-or-strong-path-of-sets-minor.md) gives the two alternatives in the cluster analysis. The proofs of the system constructions and routing results remain to be expanded, as does the passage from crossbars to an expander minor and then to a grid minor.

## Depends on

- [Grid theorem (Robertson–Seymour)](../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Grid theorem (Robertson–Seymour)](../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Balanced separators of size k+1 in graphs of treewidth at most k](../../complexity-classes/catalytic-space-and-tree-evaluation/treewidth-approximation-and-dynamic-treewidth/balanced-separators-treewidth-k.md)
- [Strong path-of-sets system](strong-path-of-sets-system.md)
- [Grid-minor extraction from a path-of-sets system](grid-minor-extraction-from-a-path-of-sets-system.md)
- [Hairy path-of-sets systems from large treewidth](hairy-path-of-sets-systems-from-large-treewidth.md)
- [Crossbar or strong path-of-sets minor](crossbar-or-strong-path-of-sets-minor.md)

## Sources

- C. Chekuri and J. Chuzhoy, "Polynomial bounds for the grid-minor theorem", *Journal of the ACM* 63(5):40:1–40:65, 2016, Theorem 1.1, [https://doi.org/10.1145/2820609](https://doi.org/10.1145/2820609).
- J. Chuzhoy and Z. Tan, "Towards tight(er) bounds for the excluded grid theorem", *Journal of Combinatorial Theory, Series B* 146:219–265, 2021, [https://doi.org/10.1016/j.jctb.2020.09.010](https://doi.org/10.1016/j.jctb.2020.09.010).
