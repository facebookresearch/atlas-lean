# Joint large deviations of the empirical measure and current of a Markov chain

For a continuous-time Markov chain, the empirical measure and the empirical current over a long time $T$ satisfy a joint large deviation principle. The rate function is an explicit sum over edges, finite only for divergence-free currents.

**Setting.** As for the [joint large deviations of the empirical measure and flow](joint-large-deviations-of-empirical-measure-and-flow.md): a continuous-time Markov chain on a countable state space $V$ with jump rates $r(x, y) \ge 0$ and path laws $P_x$, satisfying (A1) $r(x) = \sum_y r(x, y) < \infty$, (A2) no explosion and (A3) irreducibility, together with Condition C($\sigma$) for some $\sigma > 0$. Let $E = \{(y, z) : r(y, z) > 0\}$ and let $E_s = \{(y, z) : (y, z) \in E \text{ or } (z, y) \in E\}$ be its symmetrization.

**Empirical measure and current.** The empirical measure is $\mu_T = \frac{1}{T} \int_0^T \delta_{X_t}\, dt$. The empirical current is the antisymmetric function on $E_s$

$$
J_T(y, z) = \frac{1}{T} \sum_{0 \le t \le T} \Big( \mathbf{1}(X_{t-} = y,\, X_t = z) - \mathbf{1}(X_{t-} = z,\, X_t = y) \Big),
$$

so $T J_T(y, z)$ is the net number of jumps from $y$ to $z$ up to time $T$. Currents are taken in the space $L^1_a(E_s)$ of antisymmetric absolutely summable functions on $E_s$, with the bounded weak* topology described on the flow page, and $\mathcal{P}(V)$ with the topology of weak convergence. For a current $J$, $\operatorname{div} J(y) = \sum_z J(y, z)$. For $\mu \in \mathcal{P}(V)$ put $Q^\mu(y, z) = \mu(y) r(y, z)$ on $E$, and

$$
J^\mu(y, z) = \mu(y) r(y, z) - \mu(z) r(z, y), \qquad a^\mu(y, z) = 2 \sqrt{\mu(y) \mu(z) r(y, z) r(z, y)} .
$$

Let $\Phi$ be as on the flow page, and for a current $J$ put

$$
Q^{J, \mu}(y, z) = \frac{J(y, z) + \sqrt{J(y, z)^2 + 4 \mu(y) \mu(z) r(y, z) r(z, y)}}{2}, \qquad (y, z) \in E .
$$

**Theorem (Bertini–Faggionato–Gabrielli, 2015).** Under (A1)–(A3) and Condition C($\sigma$) with $\sigma > 0$, there is a [good](../../../Probability/large-deviations/large-deviation-principle/is-good-rate-function.md) [convex rate function](../../../Probability/large-deviations/large-deviation-principle/is-convex-rate-function.md) $\tilde I$ on $\mathcal{P}(V) \times L^1_a(E_s)$ such that, for every initial state $x$, every closed set $C$ and every open set $A$,

$$
\limsup_{T \to \infty} \frac{1}{T} \log P_x\big((\mu_T, J_T) \in C\big) \le -\inf_{C} \tilde I, \qquad \liminf_{T \to \infty} \frac{1}{T} \log P_x\big((\mu_T, J_T) \in A\big) \ge -\inf_{A} \tilde I .
$$

$\tilde I(\mu, J) < \infty$ requires that $\operatorname{div} J = 0$, that $J(y, z) \ge 0$ whenever $(y, z) \in E$ and $(z, y) \notin E$, and that $\sum_x \mu(x) r(x) < \infty$. When these three conditions hold,

$$
\tilde I(\mu, J) = \sum_{(y, z) \in E} \Phi\big(Q^{J, \mu}(y, z),\, Q^\mu(y, z)\big) .
$$

Moreover $\tilde I(\mu, J) = 0$ exactly at $(\mu, J) = (\pi, J^\pi)$, where $\pi$ is the unique invariant probability measure.

When $r(z, y) > 0$ whenever $r(y, z) > 0$, so that $E_s = E$, and moreover $\mu > 0$ everywhere, so that $a^\mu > 0$ on every edge, the source's (6.5) rewrites the rate function as

$$
\tilde I(\mu, J) = \frac{1}{2} \sum_{(y, z) \in E} \Psi\big(J(y, z),\, J^\mu(y, z);\, a^\mu(y, z)\big), \qquad \Psi(u, \bar u; a) = u \Big( \operatorname{arcsinh} \frac{u}{a} - \operatorname{arcsinh} \frac{\bar u}{a} \Big) - \Big( \sqrt{a^2 + u^2} - \sqrt{a^2 + \bar u^2} \Big)
$$

for $a > 0$. The source derives the theorem by contraction from the joint principle for the empirical measure and flow, through the map from a flow $Q$ to its current $Q(y, z) - Q(z, y)$. It notes that for finite $V$, (A1) and (A2) hold automatically and (A3) implies (A4), the existence and uniqueness of an invariant probability measure. Gingrich, Horowitz, Perunov and England (Phys. Rev. Lett. 116 (2016), 120601, Eqs. (9)–(10)) use this level-2.5 rate function for finite chains with $r(z, y) > 0$ whenever $r(y, z) > 0$, written as a sum over unordered edges $y < z$ and citing this source among others.

## Depends on

- [Joint large deviations of the empirical measure and flow of a Markov chain](joint-large-deviations-of-empirical-measure-and-flow.md): the setting, Condition C($\sigma$), the topologies and $\Phi$
- [Good rate function](../../../Probability/large-deviations/large-deviation-principle/is-good-rate-function.md)
- [Convex rate function](../../../Probability/large-deviations/large-deviation-principle/is-convex-rate-function.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- [Joint large deviations of the empirical measure and flow of a Markov chain](joint-large-deviations-of-empirical-measure-and-flow.md): the principle that is contracted
- [Contraction principle](../../../Probability/large-deviations/contraction-principle/satisfies-ldp-map.md): through the continuous map from flows to currents (the linked page states it for sequences; the source applies it over real times)
- Proposition 4.1 of the source (p. 2791): under (A1)–(A3), Condition C($\sigma$) implies (A4), which the flow principle assumes

## Sources

- L. Bertini, A. Faggionato and D. Gabrielli, "Flows, currents, and cycles for Markov chains: large deviation asymptotics", *Stochastic Processes and their Applications* 125 (2015), 2786–2819, §2, §4 (p. 2791) and §6, Theorem 6.1 with (6.3)–(6.5), pp. 2796–2797, [doi:10.1016/j.spa.2015.02.001](https://doi.org/10.1016/j.spa.2015.02.001).
