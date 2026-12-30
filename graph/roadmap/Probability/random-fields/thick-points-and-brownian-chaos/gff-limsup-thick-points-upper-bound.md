# Upper bound for limsup thick points of the GFF

Let $D$ be a bounded simply connected planar domain with smooth boundary. Use jointly continuous circle averages $h_r(z)$ of its zero-boundary Gaussian free field with unit logarithmic variance coefficient. Fix $a\ge 0$ and write

$$
T^+(a)=\left\{z\in D:\limsup_{r\downarrow0}\frac{h_r(z)}{\log(1/r)}\ge\sqrt{2a}\right\}.
$$

If $0\le a\le 2$, almost surely $\dim_H T^+(a)\le 2-a$. If $a>2$, almost surely $T^+(a)=\varnothing$.

## Depends on

- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Hausdorff dimension](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension/dimension-as-a-critical-exponent.md)

## Proof depends on

- [Small-scale modulus of GFF circle averages](gff-circle-average-modulus.md)
- [Expected number of high circle averages on a net](gff-high-circle-average-count.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)
- [Finite Hausdorff measure bounds dimension from above](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/dimension-upper-bound-from-finite-measure.md)

## Expansion

Supply the passage to a countable cover on compact subsets of $D$. Account for both the radial and spatial errors, and justify the threshold slack for a limsup. Link the summability estimate for covering costs and, separately, the summability needed to exclude infinitely many high centers when $a>2$.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §2, p. 8, normalization of $B$; §3, pp. 12–13, definition of $T_{\ge}^{C,s}$ and Lemma 3.1.
