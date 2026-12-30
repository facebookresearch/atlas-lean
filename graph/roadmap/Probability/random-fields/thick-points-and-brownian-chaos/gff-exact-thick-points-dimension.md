# Hu–Miller–Peres dimension of exact GFF thick points

Let $D\subsetneq\mathbb C$ be a bounded simply connected domain with smooth boundary. Let $h$ be the continuum zero-boundary Gaussian free field on $D$. Use jointly continuous circle averages $h_r(x)$, normalized by

$$
\operatorname{Var}(h_r(x))=\log(1/r)+\log\operatorname{CR}(x;D),
\qquad 0<r<\operatorname{dist}(x,\partial D),
$$

where $\operatorname{CR}(x;D)$ is the conformal radius of $D$ at $x$. For a fixed real $\gamma\ge 0$, let

$$
\mathcal T_\gamma^{\mathrm{GFF}}(D)=
\left\{x\in D:\lim_{r\downarrow0}\frac{h_r(x)}{\log(1/r)}=\gamma\right\}.
$$

If $0\le\gamma\le 2$, then almost surely

$$
\dim_H\mathcal T_\gamma^{\mathrm{GFF}}(D)=2-\frac{\gamma^2}{2}.
$$

If $\gamma>2$, then $\mathcal T_\gamma^{\mathrm{GFF}}(D)$ is almost surely empty.

In the notation of Hu, Miller and Peres, the field is $F=h/\sqrt{2\pi}$ and the circle-average set is $T^C(a;D)$ with $a=\gamma^2/2$. The slope for $F$ is $\sqrt{a/\pi}$ and the dimension for $0\le a\le 2$ is $2-a$.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Thick points of the planar Gaussian free field](thick-points-of-planar-gff.md)
- [Hausdorff dimension](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension/dimension-as-a-critical-exponent.md)

## Proof depends on

- [Lower bound and critical points for exact GFF thickness](gff-exact-thick-points-lower-bound.md)
- [Upper bound for limsup thick points of the GFF](gff-limsup-thick-points-upper-bound.md)
- [Monotonicity of Hausdorff dimension](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-dimension-monotonicity.md)

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), 896–926, [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §1, pp. 2–3, Theorem 1.2 for circle averages, as distinct from Theorem 1.1 for disk averages; pp. 4–5 for the parameter conversion; §2, p. 8, definition of $B$; §3, Lemmas 3.1 and 3.4.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge Univ. Press (2025), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3 (not read; unverified).
