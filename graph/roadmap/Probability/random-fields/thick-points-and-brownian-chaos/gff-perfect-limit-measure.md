# A finite-energy measure on perfect GFF points

Let $D$ be a bounded simply connected planar domain with smooth boundary containing the closed unit disk about every point of $H=[0,1]^2$. For fixed $0<a\le 2$ let $P(a)$ be the perfect thick points of its zero-boundary Gaussian free field on the factorial grids in $H$.

On an event of positive probability there exists a finite Borel measure $\nu$ on $H$ with $\nu(H)>0$, support contained in $P(a)$, and

$$
\iint_{H\times H}|x-y|^{-(2-a)}\,d\nu(x)\,d\nu(y)<\infty.
$$

Here $|x-y|$ is Euclidean distance. The kernel is infinite on the diagonal when $a<2$ and is identically $1$ when $a=2$.

## Depends on

- [Perfect thick points on factorial grids](gff-perfect-thick-points.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Mass and energy of weighted perfect squares](gff-perfect-square-energy.md)
- [The Paley–Zygmund inequality](../../concentration-inequalities/paley-zygmund.md)
- [Vague subsequence compactness by exhaustion on ball interiors](../../../MeasureTheory/measures/regular-measures/vague-limits-of-euclidean-radon-measures/vague-compactness-by-exhaustion-on-ball-interiors.md)

## Expansion

Link the positive-probability selection of infinitely many levels with mass bounded above and away from zero and with bounded energy. Justify passage to the limit on the compact square, including lower semicontinuity of the energy and the support condition for each closed tail union defining $P(a)$.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §3.2, proof of Lemma 3.4, p. 16, from the events $G_n$ to the limiting measure on $P(a)$.
