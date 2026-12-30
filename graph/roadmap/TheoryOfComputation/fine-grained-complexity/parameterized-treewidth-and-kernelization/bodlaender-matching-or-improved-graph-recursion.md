# Large matching or improved graph recursion in Bodlaender's algorithm

In [Bodlaender's linear-time FPT algorithm for treewidth](bodlaender-linear-time-treewidth.md): *Large matching / improved graph recursion*: either find a maximal matching $M$ of size $\Omega(n / k^3)$, contract $M$, recurse on the contracted graph $G / M$ to obtain a width-$k$ decomposition, and uncontract to a width-$(2k + 1)$ decomposition; or apply Bodlaender's simplicial-vertex elimination on the $I$-improved graph when no large matching exists.

## Depends on

- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

None.

## Expansion

A good expansion states this component exactly, with its hypotheses and running time, from a source read first-hand.

## Sources

- H. L. Bodlaender, "A linear-time algorithm for finding tree-decompositions of small treewidth", *SIAM Journal on Computing* 25(6):1305–1317, 1996, doi:10.1137/S0097539793251219 (not read; unverified).
