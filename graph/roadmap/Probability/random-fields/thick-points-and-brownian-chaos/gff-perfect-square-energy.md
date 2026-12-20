# Mass and energy of weighted perfect squares

Let $D$ be a bounded simply connected planar domain with smooth boundary containing the closed unit disk about every point of $H=[0,1]^2$. Fix $0<a\le 2$ and form the factorial grids and perfect-point events for the zero-boundary Gaussian free field on $D$.

For level $n\ge 1$, $C_n$ is the set of grid centers, $S(z,s_n)$ the square at $z$ of side $s_n=1/n!$, and $p_n(z)=\mathbb P(E^n(z))$ the probability that $z$ is $n$-perfect. For every $z\in C_n$, $p_n(z)>0$. Weight each selected square by the reciprocal of this probability: for Borel $A\subseteq H$ put

$$
\tau_n(A)=\sum_{z\in C_n}\frac{\mathbf 1_{E^n(z)}}{p_n(z)}\,|A\cap S(z,s_n)|,
$$

where $|\cdot|$ denotes planar Lebesgue measure. For a finite Borel measure $\nu$ on $H$ write

$$
I_q(\nu)=\iint_{H\times H}|x-y|^{-q}\,d\nu(x)\,d\nu(y)\qquad(q\ge 0),
$$

with kernel $+\infty$ on the diagonal for $q>0$ and constant kernel $1$ for $q=0$.
Then

$$
\mathbb E[\tau_n(H)]=1,\qquad
\sup_{n\ge 1}\mathbb E[\tau_n(H)^2]<\infty,\qquad
\sup_{n\ge 1}\mathbb E[I_{2-a}(\tau_n)]<\infty.
$$

## Depends on

- [Perfect thick points on factorial grids](gff-perfect-thick-points.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Brownian motion in a tube around a line](brownian-tube-lower-bound.md)
- [Two-point estimate for perfect GFF points](gff-perfect-pair-bound.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Supply the one-center lower bounds ensuring $p_n(z)>0$ and controlling equal-center terms. Separate the other pairs by distance, treating neighbors and pairs outside the largest separation square as well. Link the square-pair integral estimates and the uniform summation over levels.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §3.2, proof of Lemma 3.3, p. 15, lower bounds for the block and final events, and proof of Lemma 3.4, pp. 15–16, definition of $\tau_n$ through the uniform energy estimate.
