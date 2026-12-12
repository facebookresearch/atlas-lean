# Bobkov-Ledoux modified log-Sobolev inequality for Poisson measures

Poisson laws satisfy no classical logarithmic Sobolev inequality, but they satisfy a modified one with the discrete gradient, which yields concentration with Poisson-type tails for discrete Lipschitz functions.

**Theorem (Bobkov and Ledoux).** Let $\theta>0$, let $\pi_\theta$ be the Poisson distribution with mean $\theta$ on $\mathbb N=\{0,1,2,\dots\}$, and for $f:\mathbb N\to\mathbb{R}$ let $Df(k)=f(k+1)-f(k)$. Then for every $f:\mathbb N\to(0,\infty)$ with $Ef\log f<\infty$ under $\pi_\theta$,

$$
\operatorname{Ent}_{\pi_\theta}(f)\le\theta\,E_{\pi_\theta}\Big[\frac{(Df)^2}{f}\Big].
$$

Consequently, if $F:\mathbb N\to\mathbb{R}$ satisfies $|DF|\le1$, then $E_{\pi_\theta}|F|<\infty$ and for every $r\ge0$,

$$
\pi_\theta\big(F\ge E_{\pi_\theta}F+r\big)\le\exp\Big(-\frac r4\log\Big(1+\frac{r}{2\theta}\Big)\Big).
$$

No inequality of the form $\operatorname{Ent}_{\pi_\theta}(f^2)\le C\,E_{\pi_\theta}(Df)^2$ holds for all $f$.

## Expansion

Bobkov and Ledoux derive the Poisson inequality as a limit of a modified log-Sobolev inequality for Bernoulli measures on the discrete cube, tensorized over $n$ coordinates and pushed through the binomial-to-Poisson limit. The concentration bound follows from a Herbst-type argument applied to $f=e^{\lambda F}$, using $|DF|\le1$ to bound $(De^{\lambda F})^2/e^{\lambda F}$ by $(e^\lambda-1)^2e^{\lambda F}$ and integrating the resulting differential inequality for the Laplace transform. Pages needed: the Bernoulli modified log-Sobolev inequality, tensorization of entropy and the Poisson limit of binomial laws.

## Depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)

## Proof depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)
- [Efron–Stein inequality for finite i.i.d. coordinates](../../concentration-inequalities/efron-stein-inequality/efron-stein-finite-iid.md)

## Sources

- S. G. Bobkov and M. Ledoux, On modified logarithmic Sobolev inequalities for Bernoulli and Poisson measures, Journal of Functional Analysis 156(2) (1998), 347-365, main theorems, <https://doi.org/10.1006/jfan.1997.3187>
