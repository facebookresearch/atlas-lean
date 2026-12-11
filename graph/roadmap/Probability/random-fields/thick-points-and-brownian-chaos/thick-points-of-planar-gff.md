# Thick points of the planar Gaussian free field

A $\gamma$-thick point of the continuum zero-boundary 2D Gaussian free field is a point $x \in D$ at which the circle averages $h_\varepsilon(x)$ diverge linearly in $\log(1/\varepsilon)$ with slope $\gamma$.

Let $D \subsetneq \mathbb{C}$ be a bounded simply connected planar domain, and let $h$ be the continuum zero-boundary Gaussian free field on $D$ normalized so that its circle-average process $(h_\varepsilon(x))$ has variance $\operatorname{Var}(h_\varepsilon(x)) = \log(1/\varepsilon) + \log\operatorname{CR}(x; D)$ (equivalently covariance $G_D(x, y) = \log\frac{1}{|x - y|} + \log\operatorname{CR}(x; D) + o(1)$ as $y \to x$).

For a thickness parameter $\gamma \ge 0$, the set of **$\gamma$-thick points** of $h$ in $D$ is defined using the jointly continuous version of the circle-average process by

$$
\mathcal{T}_\gamma^{\mathrm{GFF}}(D) := \left\{x \in D : \lim_{\varepsilon \downarrow 0} \frac{h_\varepsilon(x)}{\log(1/\varepsilon)} = \gamma\right\}.
$$

The corresponding upper and lower thick-point sets $\mathcal{T}_\gamma^{+}(D)$ and $\mathcal{T}_\gamma^{-}(D)$ replace $\lim_{\varepsilon \downarrow 0}$ with $\limsup_{\varepsilon \downarrow 0} \ge \gamma$ and $\liminf_{\varepsilon \downarrow 0} \ge \gamma$ respectively. Under the alternative Hu–Miller–Peres normalization where $F = (2\pi)^{-1/2} h$ is defined with Dirichlet inner product $\int_D \nabla f \cdot \nabla g\,dx$, a $\gamma$-thick point of $h$ corresponds to an $a$-thick point $T(a; D)$ of $F$ with parameter $a = \gamma^2 / 2$ (satisfying $\lim_{r \downarrow 0} F_r(x)/\log(1/r) = \sqrt{a/\pi}$).

## Depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)

## Proof depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Circle averages of the planar GFF](../gaussian-multiplicative-chaos/circle-average-process-of-the-gff.md)

## Sources

- X. Hu, J. Miller, and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), 896–926, [Project Euclid](https://doi.org/10.1214/09-AOP498), Section 1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge Univ. Press (2025), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3.
