# Joint large deviations of the empirical measure and current of a Markov chain

For a continuous-time Markov chain, the empirical measure and the empirical current over a long time $T$ satisfy a joint large deviation principle. The rate function is an explicit sum over edges, finite only for divergence-free currents.

**Setting.** Let $V$ be a countable (finite or infinite) state space with the discrete topology, and let $r(x, y) \ge 0$ for $x \ne y$ in $V$ be the jump rates of a continuous-time Markov chain $(\xi_t)_{t \ge 0}$. Write $P_x$ for the law of the chain started at $x$ on the space of càdlàg paths $(X_t)_{t \ge 0}$. Assume:

- (A1) $r(x) := \sum_{y} r(x, y) < \infty$ for every $x$;
- (A2) the chain started from any $x$ does not explode, almost surely;
- (A3) the chain is irreducible.

Let $E = \{(y, z) : r(y, z) > 0\}$ be the set of ordered edges of positive rate, and $E_s = \{(y, z) : (y, z) \in E \text{ or } (z, y) \in E\}$ its symmetrization.

Assume also the source's Condition C($\sigma$) for some $\sigma > 0$: there are functions $u_n : V \to (0, \infty)$, $n \in \mathbb{N}$, with $\sum_y r(x, y) u_n(y) < \infty$ for all $x$ and $n$, bounded below by a constant $c > 0$ uniformly in $x$ and $n$, and bounded above at each $x$ uniformly in $n$. The functions $v_n = -L u_n / u_n$, where $L f(x) = \sum_y r(x, y) (f(y) - f(x))$, must converge pointwise to a function $v$ with finite level sets $\{v \le \ell\}$, and there must be a constant $C$ with $v \ge \sigma r - C$.

**Empirical measure and current.** For $T > 0$ the empirical measure is $\mu_T = \frac{1}{T} \int_0^T \delta_{X_t}\, dt$, a probability measure on $V$. The empirical current is the antisymmetric function on $E_s$

$$
J_T(y, z) = \frac{1}{T} \sum_{0 \le t \le T} \Big( \mathbf{1}(X_{t-} = y,\, X_t = z) - \mathbf{1}(X_{t-} = z,\, X_t = y) \Big),
$$

so $T J_T(y, z)$ is the net number of jumps from $y$ to $z$ up to time $T$. Currents are taken in the space $L^1_a(E_s)$ of antisymmetric absolutely summable functions on $E_s$, with the bounded weak* topology, and the probability measures $\mathcal{P}(V)$ with the topology of weak convergence. When $E$ is finite, the bounded weak* topology is the norm topology. For $\mu \in \mathcal{P}(V)$ put

$$
J^\mu(y, z) = \mu(y) r(y, z) - \mu(z) r(z, y), \qquad a^\mu(y, z) = 2 \sqrt{\mu(y) \mu(z) r(y, z) r(z, y)},
$$

and define $\Psi : \mathbb{R} \times \mathbb{R} \times [0, \infty) \to [0, \infty]$ by

$$
\Psi(u, \bar u; a) = u \Big( \operatorname{arcsinh} \frac{u}{a} - \operatorname{arcsinh} \frac{\bar u}{a} \Big) - \Big( \sqrt{a^2 + u^2} - \sqrt{a^2 + \bar u^2} \Big) \quad (a > 0), \qquad \Psi(u, \bar u; 0) = \Phi(u, \bar u),
$$

where $\Phi(q, p) = q \log(q/p) - (q - p)$ for $q, p > 0$, $\Phi(0, p) = p$ for $p \ge 0$, and $\Phi(q, 0) = +\infty$ for $q > 0$.

**Theorem (Bertini–Faggionato–Gabrielli, 2015).** Under (A1)–(A3) and Condition C($\sigma$) with $\sigma > 0$, for every initial state $x$, the laws $P_x \circ (\mu_T, J_T)^{-1}$ on $\mathcal{P}(V) \times L^1_a(E_s)$ satisfy, as $T \to \infty$, a large deviation principle with a good convex rate function $\tilde I$. Here $\tilde I(\mu, J) < \infty$ requires that $\operatorname{div} J(y) := \sum_{z} J(y, z) = 0$ for every $y$, that $J(y, z) \ge 0$ whenever $(y, z) \in E$ and $(z, y) \notin E$, and that $\sum_x \mu(x) r(x) < \infty$. When these hold,

$$
\tilde I(\mu, J) = \frac{1}{2} \sum_{(y, z) \in E_s} \Psi\big(J(y, z),\, J^\mu(y, z);\, a^\mu(y, z)\big).
$$

Moreover $\tilde I(\mu, J) = 0$ exactly at $(\mu, J) = (\pi, J^\pi)$, where $\pi$ is the unique invariant probability measure.

The source derives the theorem by contraction from its joint principle for the empirical measure and the empirical flow (its Theorem 3.2, from Bertini, Faggionato and Gabrielli, Ann. Inst. H. Poincaré Probab. Statist. 51 (2015)). It notes that for finite $V$, (A1) and (A2) hold automatically and (A3) implies the uniqueness of $\pi$. Gingrich, Horowitz, Perunov and England (Phys. Rev. Lett. 116 (2016), 120601, Eqs. (9)–(10)) use this level-2.5 rate function for finite chains with $r(z, y) > 0$ whenever $r(y, z) > 0$, written as a sum over unordered edges $y < z$ and citing this source among others.

## Depends on

- [Large deviation principle for a sequence of measures](../../../Probability/large-deviations/large-deviation-principle/satisfies-ldp.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- [Contraction principle](../../../Probability/large-deviations/contraction-principle/satisfies-ldp-map.md): from the joint principle for the empirical measure and flow

## Sources

- L. Bertini, A. Faggionato and D. Gabrielli, "Flows, currents, and cycles for Markov chains: large deviation asymptotics", *Stochastic Processes and their Applications* 125 (2015), 2786–2819, §2–§4 and §6, Theorem 6.1 with (6.3)–(6.5); numbering as in arXiv:1408.5477v1, [doi:10.1016/j.spa.2015.02.001](https://doi.org/10.1016/j.spa.2015.02.001).
