# Uniform convergence theorem for regularly varying functions

For a measurable regularly varying function, the defining ratio limit holds uniformly in the scaling factor on compact subsets of the positive half-line.

**Theorem (Uniform convergence theorem).** Let $f:(0,\infty)\to(0,\infty)$ be measurable and regularly varying with index $\rho\in\mathbb{R}$, i.e. $f(\lambda x)/f(x)\to\lambda^\rho$ as $x\to\infty$ for every $\lambda>0$. Then for every compact $K\subset(0,\infty)$,

$$
\lim_{x\to\infty}\ \sup_{\lambda\in K}\ \Big|\frac{f(\lambda x)}{f(x)}-\lambda^\rho\Big|=0 .
$$

If $\rho>0$ and $f$ is bounded on each interval $(0,b]$, the convergence is uniform in $\lambda\in(0,b]$ for every $b>0$; if $\rho<0$, it is uniform in $\lambda\in[a,\infty)$ for every $a>0$.

## Expansion

Writing $h(u)=\log f(e^u)-\rho u$ reduces the claim to slow variation: $h(u+v)-h(u)\to0$ for every $v$ implies uniform convergence for $v$ in compacts. The classical proof uses Egorov's theorem on a set of large measure and the Steinhaus-type fact that $A-A$ contains an interval when $A$ has positive measure, to transfer pointwise to uniform convergence. The extensions to unbounded ranges follow by monotone comparison using the sign of $\rho$. Pages needed: the additive formulation of slow variation and the Egorov-Steinhaus argument.

## Depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)

## Proof depends on

- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Ratio limit of a regularly varying function](../regular-variation/ratio-tendsto.md)

## Sources

- N. H. Bingham, C. M. Goldie and J. L. Teugels, Regular Variation, Encyclopedia of Mathematics and its Applications 27, Cambridge University Press (1987), Chapter 1 (Karamata Theory), Theorem 1.2.1 and Theorem 1.5.2, <https://doi.org/10.1017/CBO9780511721434>
