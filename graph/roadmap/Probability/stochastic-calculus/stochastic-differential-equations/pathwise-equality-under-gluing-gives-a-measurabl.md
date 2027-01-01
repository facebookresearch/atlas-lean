# Pathwise equality under gluing gives a measurable strong-solution functional

Let $\hat P$ be the measure obtained by [gluing two weak solutions](gluing-two-weak-solutions-over-a-common-initial.md) over the common law $\nu$ of $(X_0,B)$, with conditional laws $Q_1,Q_2$ and coordinates $(y_1,y_2,x_0,w)$. If $y_1=y_2$ $\hat P$-almost surely, then there is a jointly measurable map $F:\mathbb R\times W\to W$ such that

$$Q_1(x_0,w;\cdot)=Q_2(x_0,w;\cdot)=\delta_{F(x_0,w)}\qquad\text{for }\nu\text{-almost every }(x_0,w),$$

and hence $y_1=y_2=F(x_0,w)$ $\hat P$-almost surely, and $X^i=F(X^i_0,B^i)$ $P_i$-almost surely for $i=1,2$. No adaptedness or nonanticipation of $F$ is asserted here; that is the [causal version of the strong-solution functional](causal-nonanticipating-version-of-the-strong-sol.md).

## Depends on

- [Gluing two weak solutions over a common initial value and Brownian motion](gluing-two-weak-solutions-over-a-common-initial.md)

## Proof depends on

- [Diagonal concentration of a path-law product forces a common Dirac mass](diagonal-concentration-of-path-law-product.md)

## Expansion

The [diagonal concentration lemma](diagonal-concentration-of-path-law-product.md) identifies the two conditional laws as the same Dirac mass at any input $(x_0,w)$ where their product gives the path diagonal mass one. It remains to obtain this condition for $\nu$-almost every input by disintegrating the glued equality event, recover the common atom as a jointly measurable function on a measurable set of full $\nu$-measure and extend it by a constant, and transfer the resulting path identity using the original joint laws $Q_i\,\nu$.

## Sources

- T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*, J. Math. Kyoto Univ. 11 (1971), 155–167, main theorem argument.
- Wikipedia contributors, *Yamada–Watanabe theorem*, <https://en.wikipedia.org/wiki/Yamada%E2%80%93Watanabe_theorem>.
