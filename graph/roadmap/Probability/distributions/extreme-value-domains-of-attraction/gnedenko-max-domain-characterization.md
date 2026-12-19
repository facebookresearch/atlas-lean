# Gnedenko's characterization of maximum domains of attraction

A distribution function lies in the maximum domain of attraction of a Fréchet, reversed Weibull or Gumbel law exactly under explicit conditions on its upper tail: regular variation at infinity, regular variation at a finite endpoint, or an exponential-type ratio limit.

**Theorem (Gnedenko).** Let $F$ be a distribution function on $\mathbb{R}$ with right endpoint $x_F=\sup\{x:F(x)<1\}\in(-\infty,\infty]$, and write $\bar F=1-F$. For $\alpha>0$ let $\Phi_\alpha(x)=\exp(-x^{-\alpha})$ for $x>0$ ($\Phi_\alpha=0$ on $(-\infty,0]$), $\Psi_\alpha(x)=\exp(-(-x)^{\alpha})$ for $x<0$ ($\Psi_\alpha=1$ on $[0,\infty)$) and $\Lambda(x)=\exp(-e^{-x})$ for $x\in\mathbb{R}$.

1. $F$ is in the maximum domain of attraction of $\Phi_\alpha$ if and only if $x_F=\infty$ and $\bar F$ is regularly varying at infinity with index $-\alpha$, that is $\bar F(tx)/\bar F(t)\to x^{-\alpha}$ as $t\to\infty$ for every $x>0$.
2. $F$ is in the maximum domain of attraction of $\Psi_\alpha$ if and only if $x_F<\infty$ and $x\mapsto\bar F(x_F-1/x)$ is regularly varying at infinity with index $-\alpha$.
3. $F$ is in the maximum domain of attraction of $\Lambda$ if and only if there is a positive measurable function $a$ on $(-\infty,x_F)$ such that, for every $x\in\mathbb{R}$,

$$
\lim_{t\uparrow x_F}\frac{\bar F(t+x\,a(t))}{\bar F(t)}=e^{-x}.
$$

In case 1 one may take norming constants $a_n=F^{\leftarrow}(1-1/n)$, $b_n=0$; in case 2, $a_n=x_F-F^{\leftarrow}(1-1/n)$, $b_n=x_F$; in case 3, $b_n=F^{\leftarrow}(1-1/n)$ and $a_n=a(b_n)$, where $F^{\leftarrow}$ is the left-continuous generalized inverse.

## Expansion

The proof splits into three equivalences sharing one reduction: by the exact law $P(M_n\le a_nx+b_n)=F(a_nx+b_n)^n$, convergence to $G$ is equivalent to $n\bar F(a_nx+b_n)\to-\log G(x)$ at continuity points. Each direction then needs a separate lemma: sufficiency is a direct computation with the stated norming constants, while necessity requires the convergence-of-types argument to pin the norming sequences and the passage from integer $n$ to continuous $t$ via monotonicity of $\bar F$. The Gumbel case needs the auxiliary function as a mean-excess function and a lemma that the ratio limit is locally uniform.

## Depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)
- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)

## Proof depends on

- [Maximum domain of attraction](../distribution-functions/extreme-value-distributions/maxima-attraction.md)
- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)
- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)
- [The exact law of a sample maximum](../distribution-functions/extreme-value-distributions/iid-maximum.md)

## Sources

- B. Gnedenko, Sur la distribution limite du terme maximum d'une série aléatoire, Annals of Mathematics 44(3) (1943), 423-453, characterization theorems for the three limit types, <https://doi.org/10.2307/1968974>
- L. de Haan and A. Ferreira, Extreme Value Theory: An Introduction, Springer Series in Operations Research and Financial Engineering, Springer (2006), Chapter 1 (Limit Distributions and Domains of Attraction), <https://doi.org/10.1007/0-387-34471-3>
