# Locally Lipschitz SDEs up to the exit time

Let $D=(\ell,r)$ with $-\infty\le\ell<r\le\infty$, let $b,\sigma:D\to\mathbb R$ be locally Lipschitz, let $x\in D$, and let $B$ be an $(\mathcal F_t)$-Brownian motion. Choose compact intervals $[\ell_n,r_n]\uparrow D$ with $x\in(\ell_1,r_1)$. Then there are a stopping time $\zeta$ and a continuous adapted process $X$ on $[0,\zeta)$ with values in $D$ such that, with $\tau_n=\inf\{t:X_t\notin(\ell_n,r_n)\}$,

$$\tau_n\uparrow\zeta,\qquad X_{t\wedge\tau_n}=x+\int_0^{t\wedge\tau_n}b(X_s)\,ds+\int_0^{t\wedge\tau_n}\sigma(X_s)\,dB_s\quad(t\ge0,\ n\ge1),$$

and the solution is unique: any other such pair $(X',\zeta')$ has $\zeta'=\zeta$ and $X'=X$ on $[0,\zeta)$ almost surely. The time $\zeta$ is the exit time from $D$; for $D=\mathbb R$ it is the explosion time. The solution is obtained by patching the [strong solutions for Lipschitz coefficients](../sde-lipschitz-exists-unique.md) of truncated equations and stopping at exit times of compacts.

## Depends on

- [Real Brownian motion: Brownian finite-dimensional laws and almost surely continuous paths](../construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Measurability at the current time](../../stochastic-processes/adapted-processes/measurability-at-the-current-time.md)
- [Observable stopping decisions](../../stochastic-processes/stopping-times/observable-stopping-decisions.md)
- [Itô integral process](../it-integral/ito-integral-2.md)

## Proof depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../sde-lipschitz-exists-unique.md)
- [Difference isometry](../it-integral/ito-integral-isometry-sub.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Hitting times of open sets by right-continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-of-right-continuous-proc.md)

## Expansion

- Globally Lipschitz extensions $b_n,\sigma_n$ to $\mathbb R$ of the restrictions of $b,\sigma$ to $[\ell_n,r_n]$.
- Pathwise uniqueness for the stopped equation on each $[\ell_n,r_n]$ and almost sure agreement of the $n$-th and $(n+1)$-st truncated solutions for all $t\le\tau_n$.
- Existence of a continuous adapted process on $[0,\zeta)$ agreeing almost surely with each truncated solution up to the corresponding $\tau_n$.
- Almost sure convergence of $X_t$ to $\ell$ or $r$ as $t\uparrow\zeta$ on $\{\zeta<\infty\}$.
- Almost sure equality of the lifetimes for any two exhaustions of $D$ by compact intervals.

## Sources

- L. C. G. Rogers and D. Williams, *Diffusions, Markov Processes and Martingales, Volume 2: Itô Calculus*, 2nd ed., Cambridge Mathematical Library, 2000, <https://doi.org/10.1017/CBO9780511805141>, local existence up to explosion (topic).
