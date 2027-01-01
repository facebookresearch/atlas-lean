# Hausdorff dimension of limsup thick points of the GFF

Let $D\subsetneq\mathbb C$ be a bounded simply connected domain with smooth boundary. Let $h$ be the continuum zero-boundary Gaussian free field on $D$ with jointly continuous circle averages $h_r(x)$ of variance $\log(1/r)+\log\operatorname{CR}(x;D)$, where $\operatorname{CR}(x;D)$ is the conformal radius at $x$. Use radii $0<r<\operatorname{dist}(x,\partial D)$.

For each fixed $\gamma\in[0,2]$, the upper thick-point set

$$
\mathcal T^+_\gamma(D)=
\left\{x\in D:\limsup_{r\downarrow0}\frac{h_r(x)}{\log(1/r)}\ge\gamma\right\}
$$

almost surely has Hausdorff dimension

$$
\dim_H\mathcal T^+_\gamma(D)=2-\frac{\gamma^2}{2}.
$$

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Hausdorff dimension](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension/dimension-as-a-critical-exponent.md)

## Proof depends on

- [Hu–Miller–Peres dimension of exact GFF thick points](gff-exact-thick-points-dimension.md)
- [Upper bound for limsup thick points of the GFF](gff-limsup-thick-points-upper-bound.md)
- [Monotonicity of Hausdorff dimension](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension-monotonicity.md)

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §1, p. 3, Theorem 1.2 and the limsup variant immediately following it; p. 5, comparison of the sets; §2, p. 8, normalization of $B$; §3, p. 12, definition of $T_{\ge}^{C,s}$ and Lemma 3.1.
