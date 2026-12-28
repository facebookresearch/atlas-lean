# Domino complexity for nonempty rhombus subshifts

Let $\mathcal S$ be a finite set of nondegenerate rhombus shapes up to translation, and let $X$ be a nonempty subshift of edge-to-edge tilings of $\mathbb R^2$ by translates of these shapes. Write $\mathrm{Domino}(X)$ for the decision problem on finite edge-colored tilesets containing at least one tile of each shape in $\mathcal S$. A yes-instance admits a plane tiling by translates of the input tiles with matching colors across shared edges and with uncolored tiling in $X$.

For every such fixed $X$, the problem $\mathrm{Domino}(X)$ is $\Pi^0_1$-hard under total computable many-one reductions, and hence is undecidable. No effective presentation of $X$ is required for this hardness assertion.

If $X$ is effective, meaning that it is specified by a finite or computably listed family of forbidden uncolored patterns up to translation, then $\mathrm{Domino}(X)$ is $\Pi^0_1$-complete and computably many-one equivalent to the classical square-grid Wang domino problem.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)
- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [The arithmetical hierarchy](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [A many-one reduction from Wang tiling to rhombus domino problems](wang-to-rhombus-domino-reduction.md)
- [Completeness of the classical Wang domino problem](classical-wang-domino-completeness.md)
- [Finite patch tests for the rhombus domino problem](finite-patch-tests-for-rhombus-domino.md)

## Sources

- Benjamin Hellouin de Menibus, Victor H. Lutfalla and Camille Noûs, "The Domino problem is undecidable on every rhombus subshift", [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1), Section 1, Theorem 1; Section 2.3, Definitions 9–11 and Lemma 12; Section 3.1, Proposition 16; and Section 3.3, Theorem 26 and the completeness statement immediately following it.
