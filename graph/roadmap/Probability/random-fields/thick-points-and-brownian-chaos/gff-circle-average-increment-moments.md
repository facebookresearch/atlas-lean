# Moments of increments of GFF circle averages

Let $D$ be a bounded simply connected planar domain with smooth boundary. Write $F_r(z)$ for the circle average of the zero-boundary Gaussian free field with Dirichlet inner product $\int_D\nabla f\cdot\nabla g\,dx$ on smooth compactly supported test functions $f,g$. We write $h_r(z)=\sqrt{2\pi}F_r(z)$ for the normalization with unit logarithmic variance coefficient.

For each real $p>1$ there is a finite constant $C_p$ such that

$$
\mathbb E\bigl[|F_r(z)-F_s(w)|^p\bigr]
\le C_p\left(\frac{\|(z,r)-(w,s)\|_2}{\min(r,s)}\right)^{p/2}
$$

for all $z,w\in D$ and $0<r,s\le 1$ with $r<\operatorname{dist}(z,\partial D)$ and $s<\operatorname{dist}(w,\partial D)$. The norm is Euclidean on $\mathbb R^2\times\mathbb R$.

## Depends on

- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)
- [Planar Dirichlet inner product and Green's function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)

## Proof depends on

- [Weak maximum principle for harmonic functions](../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Absolute moments of a centered Gaussian are integrable](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integrable-abs-rpow-gaussian-real.md)
- [Scaling of the absolute moments of a centered Gaussian](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integral-abs-rpow-gaussian-real.md)

## Expansion

Supply the covariance estimate in the proof of Proposition 2.1, including the circle potential and the control of its harmonic correction, before passing from the second moment to exponent $p$.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), §1, p. 1, Dirichlet inner product; §2, pp. 8–10, normalization of $B$ and proof of Proposition 2.1, (2.5) through the final moment estimate.
