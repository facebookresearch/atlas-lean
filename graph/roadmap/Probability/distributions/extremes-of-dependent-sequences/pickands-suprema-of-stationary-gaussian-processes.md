# Pickands' theorem on suprema of stationary Gaussian processes

For a stationary Gaussian process whose correlation behaves like 1 - C|t|^alpha near zero, the probability that its supremum over an interval exceeds a high level is asymptotic to an explicit constant times u^{2/alpha} times the normal tail.

**Theorem (Pickands).** Let $(X(t))_{t\ge0}$ be a separable stationary centred Gaussian process with $EX(t)^2=1$ and covariance $r(t)=EX(0)X(t)$ satisfying, for some $\alpha\in(0,2]$ and $C>0$,

$$
r(t)=1-C|t|^{\alpha}+o(|t|^{\alpha})\quad(t\to0),\qquad r(t)<1\ \text{for } t\ne0 .
$$

Let $\Psi(u)=1-\Phi(u)$ be the standard normal tail. Then there is a constant $H_\alpha\in(0,\infty)$ (Pickands' constant), depending only on $\alpha$, such that for every $T>0$,

$$
P\Big(\sup_{0\le t\le T}X(t)>u\Big)\sim T\,C^{1/\alpha}H_\alpha\,u^{2/\alpha}\,\Psi(u)\qquad(u\to\infty).
$$

If moreover $r(t)\log t\to0$ as $t\to\infty$, let $b_T$ be the largest solution of $T\,C^{1/\alpha}H_\alpha\,b_T^{2/\alpha}\Psi(b_T)=1$ (defined for large $T$, with $b_T\sim\sqrt{2\log T}$). Then for every $x\in\mathbb{R}$,

$$
\lim_{T\to\infty}P\Big(b_T\Big(\sup_{0\le t\le T}X(t)-b_T\Big)\le x\Big)=\exp(-e^{-x}).
$$

## Expansion

The fixed-window asymptotic discretizes time at mesh $u^{-2/\alpha}$, shows that conditionally on a high value the rescaled process converges to $\sqrt2B_{\alpha/2}(t)-|t|^\alpha$ with $B_{\alpha/2}$ fractional Brownian motion of Hurst index $\alpha/2$, and defines $H_\alpha=\lim_{S\to\infty}S^{-1}E\exp(\sup_{t\le S}(\sqrt2B_{\alpha/2}(t)-|t|^\alpha))$; a double-sum argument controls pairs of distant subintervals. For the Gumbel limit, with $u=b_T+x/b_T$ one has $T C^{1/\alpha}H_\alpha u^{2/\alpha}\Psi(u)\to e^{-x}$, and splitting $[0,T]$ into long blocks separated by short gaps, a normal comparison lemma under $r(t)\log t\to0$ makes block maxima asymptotically independent, so $P(\sup_{[0,T]}X\le u)\to\exp(-e^{-x})$. Pages needed: Pickands' constant, the local limit to fractional Brownian motion, the double-sum bound and the continuous-time normal comparison lemma.

## Depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)

## Proof depends on

- [Three types of normalized maxima](../distribution-functions/extreme-value-distributions/gev-types.md)

## Sources

- J. Pickands III, Upcrossing probabilities for stationary Gaussian processes, Transactions of the American Mathematical Society 145 (1969), 51-73, main theorem, <https://doi.org/10.1090/S0002-9947-1969-0250367-X>
- M. R. Leadbetter, G. Lindgren and H. Rootzén, Extremes and Related Properties of Random Sequences and Processes, Springer Series in Statistics, Springer (1983), Chapter 12 (Maxima and Crossings of Nondifferentiable Normal Processes), <https://doi.org/10.1007/978-1-4612-5449-2>
