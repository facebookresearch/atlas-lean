# Nerman's theorem for supercritical Crump-Mode-Jagers processes

For supercritical Crump–Mode–Jagers processes, population counts weighted by a random characteristic with an exponential envelope grow like $e^{\alpha t}$ times the limit of the intrinsic martingale.

**Theorem (Nerman).** Consider a Crump–Mode–Jagers branching process started from one ancestor born at time $0$, in which each individual $x$ born at time $\sigma_x$ has a reproduction point process $\xi_x$ on $(0,\infty)$ (ages at which it bears children), i.i.d. over individuals, with intensity measure $\mu=\mathbb E\xi$. Assume:

1. $\mu$ is non-lattice and there is a Malthusian parameter $\alpha>0$ with $\int_0^\infty e^{-\alpha t}\mu(dt)=1$;
2. $\int_0^\infty e^{-\lambda t}\mu(dt)<\infty$ for some $\lambda<\alpha$;
3. with $\hat\xi=\int_0^\infty e^{-\alpha t}\xi(dt)$, $\mathbb E[\hat\xi\log^+\hat\xi]<\infty$.

Let $\beta=\int_0^\infty te^{-\alpha t}\mu(dt)\in(0,\infty)$ and let $W$ be the almost sure limit of the intrinsic martingale. Let $\phi$ be a random characteristic: a nonnegative process with càdlàg paths, $\phi(s)=0$ for $s<0$, such that the pairs $(\xi_x,\phi_x)$ are i.i.d. over individuals, and suppose that $\mathbb E\bigl[\sup_{s\ge0}e^{-\lambda s}\phi(s)\bigr]<\infty$ for some $\lambda<\alpha$. With $Z^\phi_t=\sum_x\phi_x(t-\sigma_x)$,

$$e^{-\alpha t}Z^\phi_t\to\frac{\int_0^\infty e^{-\alpha s}\,\mathbb E\phi(s)\,ds}{\beta}\,W\qquad\text{almost surely as }t\to\infty,$$

and $\Pr(W>0)$ equals the probability of survival.

## Expansion

Define the intrinsic martingale over the stopping lines of individuals born after successive generations and prove its uniform integrability under the x log x condition. Prove the convergence of expectations by the key renewal theorem applied to the renewal equation satisfied by the mean count. For almost sure convergence, decompose the population at a large time into subtrees of individuals born before that time, use the exponential envelopes on the reproduction intensity and on the characteristic to control the contribution of old individuals uniformly, and apply a strong law of large numbers to the independent subtrees, following Nerman's truncation and approximation of characteristics.

## Depends on

- [The Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-theorem.md)
- [Renewal processes](../../point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [The Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-theorem.md)
- [Elementary renewal theorem](../../point-processes/renewal-processes/elementary-renewal-theorem.md)

## Sources

- O. Nerman, On the convergence of supercritical general (C-M-J) branching processes, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 57 (1981), 365-395, Theorem 5.4, <https://doi.org/10.1007/BF00534830>.
