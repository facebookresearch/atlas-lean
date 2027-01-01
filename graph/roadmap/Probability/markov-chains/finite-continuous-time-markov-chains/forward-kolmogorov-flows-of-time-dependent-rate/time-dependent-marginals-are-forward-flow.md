# One-time marginals of a time-dependent chain are the forward flow

Let $P$ be the [path law of a finite continuous-time Markov chain with time-dependent rates](time-dependent-ctmc-path-law.md), built from an initial law $p_0$ and rates $\tau \mapsto r_\tau$ continuous on $[0, t]$.

**Claim.** For every $\tau \in [0, t]$ and every state $n$,

$$P\bigl(n(\tau) = n\bigr) = p(n, \tau),$$

where $p$ is the [unique](forward-flow-unique.md) [forward Kolmogorov flow](is-forward-flow.md) from $p_0$ for the rate path $\tau \mapsto r_\tau$.

In particular $p(n, \tau) > 0$ exactly when the chain can occupy $n$ at time $\tau$, which is what lets $-\ln p(n(\tau), \tau)$ be used along trajectories.

## Depends on

- [Path law of a finite continuous-time Markov chain with time-dependent rates](time-dependent-ctmc-path-law.md)
- [Forward Kolmogorov flow](is-forward-flow.md)
- [Existence of forward flows](exists-is-forward-flow.md)
- [Uniqueness of forward flows](forward-flow-unique.md)

## Proof depends on

- [Path law of a finite continuous-time Markov chain with time-dependent rates](time-dependent-ctmc-path-law.md)
- [Uniqueness of forward flows](forward-flow-unique.md)

## Proof outline

Write $\pi(n, \tau) = P(n(\tau) = n)$. Let $0 \le \tau < t$. Conditioning on the first jump after $\tau$ and on the state before it, the jump-time density of the path law gives, for small $h$ with $0 < h \le t - \tau$,

$$\pi(n, \tau + h) = \pi(n, \tau)\bigl(1 - R_\tau(n)h\bigr) + \sum_{m \ne n} \pi(m, \tau)\, r_\tau(m, n)\, h + o(h),$$

with $R_\tau(n) = \sum_{m \ne n} r_\tau(n, m)$ the escape rate, because the probability of two or more jumps in $[\tau, \tau + h]$ is $O(h^2)$ when the rates are bounded, which continuity on the compact $[0, t]$ supplies. Dividing by $h$ and letting $h \to 0^+$ gives the right derivative $\partial^+_\tau \pi(\cdot, \tau) = \pi(\cdot, \tau) Q(\tau)$ on $[0, t)$, with $Q(\tau)$ the rate matrix of $r_\tau$. A jump at a fixed time has probability zero, so $\pi$ is continuous on $[0, t]$, and so is $\pi Q$. A continuous function whose right derivative is continuous is differentiable with that derivative, so the equation $\partial_\tau \pi = \pi Q$ holds on $(0, t)$ and $\pi$ is a forward flow from $p_0$. Uniqueness of forward flows identifies it with $p$.

## Sources

- U. Seifert, Stochastic thermodynamics, fluctuation theorems and molecular machines, Rep. Prog. Phys. 75 (2012), 126001, Sec. 6.1.1, Eq. (110) (the master equation for a driven jump process, whose solution is the one-time law used along trajectories in Eqs. (120) and (122)). <https://arxiv.org/abs/1205.4176>
- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Chapter 2 (the forward equation for a finite chain, in the time-homogeneous case).
