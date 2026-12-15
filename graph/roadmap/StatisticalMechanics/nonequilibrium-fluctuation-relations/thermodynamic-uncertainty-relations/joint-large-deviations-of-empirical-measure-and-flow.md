# Joint large deviations of the empirical measure and flow of a Markov chain

For a continuous-time Markov chain, the empirical measure and the empirical flow (the number of jumps along each edge per unit time) over a long time $T$ satisfy a joint large deviation principle. The rate function is an explicit sum of Poisson rate functions over the edges, finite only for divergence-free flows.

**Setting.** Let $V$ be a countable (finite or infinite) state space with the discrete topology, and let $r(x, y) \ge 0$ for $x \ne y$ in $V$ be the jump rates of a continuous-time Markov chain. Write $P_x$ for the law of the chain started at $x$ on the space of càdlàg paths $(X_t)_{t \ge 0}$. Assume:

- (A1) $r(x) := \sum_y r(x, y) < \infty$ for every $x$;
- (A2) the chain started from any $x$ does not explode, almost surely;
- (A3) the chain is irreducible;
- (A4) it has a unique invariant probability measure $\pi$.

Assume also Condition C($\sigma$) for some $\sigma > 0$. There are functions $u_n : V \to (0, \infty)$, $n \in \mathbb{N}$, with $\sum_y r(x, y) u_n(y) < \infty$ for all $x$ and $n$, bounded below by a constant $c > 0$ uniformly in $x$ and $n$, and bounded above at each $x$ uniformly in $n$. Moreover, the functions $v_n = -L u_n / u_n$, where $L f(x) = \sum_y r(x, y) (f(y) - f(x))$, converge pointwise to a function $v$ with finite level sets $\{v \le \ell\}$, and $v \ge \sigma r - C$ for a constant $C$.

**Empirical measure and flow.** Let $E = \{(y, z) : r(y, z) > 0\}$. For $T > 0$ the empirical measure is $\mu_T = \frac{1}{T} \int_0^T \delta_{X_t}\, dt$. The empirical flow is

$$
Q_T(y, z) = \frac{1}{T} \sum_{0 \le t \le T} \mathbf{1}(X_{t-} = y,\, X_t = z), \qquad (y, z) \in E,
$$

so $T Q_T(y, z)$ is the number of jumps from $y$ to $z$ up to time $T$. Flows are taken in the space $L^1_+(E)$ of nonnegative absolutely summable functions on $E$. That space carries the bounded weak* topology: a set is open when its intersection with each ball $\{\|Q\|_1 \le \ell\}$ is open for the weak* topology, the weakest topology making $Q \mapsto \sum_{e} Q(e) f(e)$ continuous for every $f$ vanishing at infinity on $E$. When $E$ is finite this is the norm topology. Probability measures $\mathcal{P}(V)$ carry the topology of weak convergence. For a flow $Q$, $\operatorname{div} Q(y) = \sum_{z} Q(y, z) - \sum_z Q(z, y)$. For $\mu \in \mathcal{P}(V)$, $Q^\mu(y, z) = \mu(y) r(y, z)$. Let $\Phi(q, p) = q \log(q/p) - (q - p)$ for $q, p > 0$, $\Phi(0, p) = p$ for $p \ge 0$, and $\Phi(q, 0) = +\infty$ for $q > 0$. Put

$$
I(\mu, Q) = \sum_{(y, z) \in E} \Phi\big(Q(y, z),\, Q^\mu(y, z)\big) \quad\text{if } \operatorname{div} Q = 0 \text{ and } \textstyle\sum_x \mu(x) r(x) < \infty, \qquad I(\mu, Q) = +\infty \text{ otherwise.}
$$

**Theorem (Bertini–Faggionato–Gabrielli, 2015).** Under (A1)–(A4) and Condition C($\sigma$) with $\sigma > 0$, the function $I$ is a [good](../../../Probability/large-deviations/large-deviation-principle/is-good-rate-function.md) [convex rate function](../../../Probability/large-deviations/large-deviation-principle/is-convex-rate-function.md) on $\mathcal{P}(V) \times L^1_+(E)$. For every nonempty finite set $K \subseteq V$, every closed set $C$ and every open set $A$ of $\mathcal{P}(V) \times L^1_+(E)$,

$$
\limsup_{T \to \infty} \sup_{x \in K} \frac{1}{T} \log P_x\big((\mu_T, Q_T) \in C\big) \le -\inf_{C} I, \qquad \liminf_{T \to \infty} \inf_{x \in K} \frac{1}{T} \log P_x\big((\mu_T, Q_T) \in A\big) \ge -\inf_{A} I .
$$

Moreover $I(\mu, Q) = 0$ exactly at $(\mu, Q) = (\pi, Q^\pi)$.

The source states the theorem under (A1)–(A4) and at least one of two conditions: Condition C($\sigma$) (its Condition 2.2) and a logarithmic Sobolev condition (its Condition 2.4). Here it is stated under the first. Its limits are taken over real times $T \to \infty$, as written above. The compact subsets of $V$ in the discrete topology are its finite subsets.

## Depends on

- [Good rate function](../../../Probability/large-deviations/large-deviation-principle/is-good-rate-function.md)
- [Convex rate function](../../../Probability/large-deviations/large-deviation-principle/is-convex-rate-function.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- The Donsker–Varadhan large deviation principle for the empirical process of the chain, which the source projects onto the empirical measure and flow (its §6)
- Exponential tightness of the empirical flow under Condition C($\sigma$) (its §3)
- For the source's direct proof (its §5): exponential tilting of the Markov measure and a general large deviation lower bound

## Sources

- L. Bertini, A. Faggionato and D. Gabrielli, "Large deviations of the empirical flow for continuous time Markov chains", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 51 (2015), 867–900, §2, (A1)–(A4) (p. 869), Condition 2.2 (p. 871), Condition 2.4 (p. 872), and (2.11)–(2.14) with Theorem 2.7 (p. 873); the same numbering in [arXiv:1210.2004v3](https://arxiv.org/abs/1210.2004v3), [doi:10.1214/14-AIHP601](https://doi.org/10.1214/14-AIHP601).
- L. Bertini, A. Faggionato and D. Gabrielli, "Flows, currents, and cycles for Markov chains: large deviation asymptotics", *Stochastic Processes and their Applications* 125 (2015), 2786–2819, §3, Theorem 3.2, pp. 2790–2791; the same numbering in [arXiv:1408.5477v1](https://arxiv.org/abs/1408.5477v1), [doi:10.1016/j.spa.2015.02.001](https://doi.org/10.1016/j.spa.2015.02.001).
