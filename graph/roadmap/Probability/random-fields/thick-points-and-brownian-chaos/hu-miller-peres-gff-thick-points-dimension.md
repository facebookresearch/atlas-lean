# Hu–Miller–Peres Hausdorff dimension of thick points of the 2D GFF

Let $D$ be a bounded simply connected planar domain with smooth boundary, and let $h$ be the [zero-boundary continuum Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md) in the normalization of the [circle-average process](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md). Use its jointly continuous version $h_r(z)$ for $0<r<\operatorname{dist}(z,\partial D)$, with variance $\log(1/r)+\log\operatorname{CR}(z;D)$, where $\operatorname{CR}(z;D)$ is the conformal radius. Write $\mathcal T_\gamma$ for the [exact-limit thick-point set](thick-points-of-planar-gff.md) in $D$, where $h_r(z)/\log(1/r)$ tends to $\gamma$, and $\mathcal T_\gamma^+$ for the set where its limsup is at least $\gamma$.

For each fixed $\gamma\in[0,2]$, almost surely

$$
\dim_{\mathrm H}\mathcal T_\gamma=\dim_{\mathrm H}\mathcal T_\gamma^+=2-\frac{\gamma^2}{2}.
$$

Almost surely $\mathcal T_2$ is nonempty, $\mathcal T_\gamma^+$ is empty for every $\gamma>2$, and

$$
\sup_{z\in D}\limsup_{r\downarrow0}\frac{h_r(z)}{\log(1/r)}=2.
$$

## Depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md): $\dim_{\mathrm H}$ is the Hausdorff dimension, the infimum of nonnegative exponents at which the Hausdorff measure is zero.

## Proof depends on

- [Upper bound for the limsup thick-point set of the planar GFF](gff-limsup-thick-points-upper-bound.md)
- [Hausdorff measure lower bounds for exact GFF thick points](gff-exact-thick-points-measure-lower-bound.md)

## Remarks

In the normalization of Hu, Miller and Peres, $F=(2\pi)^{-1/2}h$ and $a=\gamma^2/2$. Their circle-average set $T^C(a;D)$ uses the slope $\sqrt{a/\pi}$ and has dimension $2-a$ for $0\le a\le2$. Their disk-average set $T(a;D)$ is a separate regularization, with the same dimension and supercritical emptiness conclusions in Theorem 1.1. See [the Hausdorff measure lower bounds](gff-exact-thick-points-measure-lower-bound.md) for the critical counting-measure statement. The dimension assertion here is for fixed $\gamma$; it does not assert a single event on which the dimension equality holds for all real $\gamma$.

## Sources

- X. Hu, J. Miller and Y. Peres, [*Thick points of the Gaussian free field*](https://doi.org/10.1214/09-AOP498), *Ann. Probab.* 38 (2010), 896–926, read in [arXiv:0902.3842v2](https://arxiv.org/pdf/0902.3842v2): §1, Theorem 1.1, p. 2 (disk averages), Theorem 1.2 and the paragraph following it, p. 3 (circle averages, critical nonemptiness and the limsup variant); §2, pp. 8–9 (normalization); §3, Lemmas 3.1 and 3.4, pp. 12–13 and 16–17 (upper and lower bounds, including the maximum threshold).
- N. Berestycki and E. Powell, [*Gaussian Free Field and Liouville Quantum Gravity*](https://doi.org/10.1017/9781009405492), Cambridge University Press, read in [arXiv:2404.16642v2](https://arxiv.org/pdf/2404.16642v2): §1.13, Definition 1.60 and Theorem 1.61, p. 51, in the variance-$\log(1/r)+O(1)$ normalization.
