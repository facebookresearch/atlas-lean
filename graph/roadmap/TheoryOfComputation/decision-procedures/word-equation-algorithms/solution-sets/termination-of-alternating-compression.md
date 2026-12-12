# Termination of alternating block and pair compression

Fix a solution $(\mathrm{id},\sigma_0)$ at an initial vertex of the equation graph in §2.9 of Ciobanu, Diekert and Elder. The prescribed alternation of block and pair compression, following arcs with the forward property for the given solution, terminates at a final vertex.

At a current vertex with variable set $\mathcal X$ and solution $(\alpha,\sigma)$, the quantity used for termination is the total length of the decoded variable images:

$$
\sum_{X\in\mathcal X}|\alpha(\sigma(X))|.
$$

No arc used in the procedure increases this sum. A substitution arc popping a constant $b$ from a variable, $X\mapsto bX$, strictly decreases it. An infinite alternation would take infinitely many such arcs at the first step of block compression. This is a descent argument for a fixed solution, not the bound on the lengths of the stored equations.

## Depends on

- [The extended-equation graph and its finite control](extended-equation-graph-and-finite-control.md)

## Proof depends on

- [Transporting solutions across an equation-graph arc](solution-transport-across-an-arc.md)

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), §2.9, Lemma 8 (“Termination”) and its proof. For the general monoid construction, §4.1 reuses the standard block stage; §4 also treats non-standard blocks.
