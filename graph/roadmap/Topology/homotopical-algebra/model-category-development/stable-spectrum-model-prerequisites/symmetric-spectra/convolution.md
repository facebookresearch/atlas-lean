# Convolution of symmetric sequences

Let $V$ be a complete and cocomplete closed symmetric monoidal category with unit $\mathbf 1$. For symmetric sequences $X,Y$ in $V$, use their presentation on finite sets and bijections. Their convolution has value at a finite set $E$ given by

$$
(X\star Y)(E)=\coprod_{A\sqcup B=E} X(A)\otimes Y(B),
$$

where the indices are ordered pairs of disjoint subsets with union $E$. The unit sequence has value $\mathbf 1$ in degree zero and the initial object in all positive degrees.

If $C$ is complete and cocomplete and is enriched, tensored and cotensored over $V$, the same formula gives the action of $V^\Sigma$ on $C^\Sigma$: take $X$ in $C^\Sigma$, $Y$ in $V^\Sigma$ and use the tensor of $C$ with $V$ in each summand.

## Depends on

- [Symmetric sequences in a category](sequences.md)
- [Monoidal closed category](../../../../../CategoryTheory/monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [Enriched categories and functor mapping objects](../../../../../CategoryTheory/enriched-categories/development-route/enriched-functor-mapping.md)
- [Diagram models and Day convolution](../../diagram-models-realization.md)

## Sources

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/pdf/math/0004051v3), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; author version arXiv:math/0004051v3, §6, standing assumptions on p. 28 and the convolution and tensor formulas following Definition 6.1 on p. 29.
