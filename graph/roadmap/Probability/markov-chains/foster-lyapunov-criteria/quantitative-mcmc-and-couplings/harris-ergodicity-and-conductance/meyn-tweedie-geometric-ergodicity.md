# Meyn–Tweedie geometric ergodicity theorem

A $\psi$-irreducible, aperiodic Markov chain admitting a geometric Foster–Lyapunov drift toward a petite set possesses a unique invariant probability measure $\pi$ with $\pi(V) < \infty$ and converges geometrically in $V$-norm from every starting state.

Let $P$ be a $\psi$-irreducible and aperiodic Markov transition kernel on a measurable space $(\mathcal{X}, \mathcal{B})$ with countably generated $\mathcal{B}$. Suppose there exist a petite set $C \in \mathcal{B}$, constants $\lambda \in [0, 1)$ and $b \in [0, \infty)$, and a measurable function $V : \mathcal{X} \to [1, \infty]$ finite at some $x_0 \in \mathcal{X}$ satisfying the geometric drift condition

$$
PV(x) \le \lambda V(x) + b \, \mathbf{1}_C(x) \qquad \text{for all } x \in \mathcal{X}.
$$

Then:

1. $P$ is positive Harris recurrent on the absorbing full set $\{x \in \mathcal{X} : V(x) < \infty\}$, with a unique invariant probability measure $\pi$ satisfying $\pi(V) = \int_{\mathcal{X}} V \, d\pi < \infty$.
2. There exist constants $R < \infty$ and $r > 1$ (equivalently $\rho = r^{-1} \in (0, 1)$) such that for every $x \in \mathcal{X}$ with $V(x) < \infty$ and every $n \ge 0$,

$$
\|P^n(x, \cdot) - \pi\|_V = \sup_{|f| \le V} \left| \int_{\mathcal{X}} f(y) \, P^n(x, dy) - \int_{\mathcal{X}} f(y) \, \pi(dy) \right| \le R \, V(x) \, \rho^n.
$$

Conversely, if $P$ is $\psi$-irreducible, aperiodic, and $V$-geometrically ergodic for a finite measurable $V \ge 1$, then $P$ satisfies a geometric drift condition toward a petite set.

## Depends on

- [Harris recurrence on a general state space](harris-recurrence-general-state-space.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Harris recurrence on a general state space](harris-recurrence-general-state-space.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Hairer–Mattingly weighted total-variation contraction theorem](hairer-mattingly-harris-ergodic-theorem.md)
- [Foster's criterion for positive recurrence](../../foster-s-criterion-for-positive-recurrence.md)
- [Optional stopping for submartingales at a bounded stopping time](../../../../martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Expansion

Decompose into: (a) Nummelin split-chain construction turning a small set into an accessible atom; (b) Kendall's renewal theorem for geometric tails of return times to an atom; (c) equivalence of small sets and petite sets for $\psi$-irreducible aperiodic chains; (d) coupling of the split chain establishing $V$-norm geometric decay; and (e) the converse construction of a geometric Lyapunov function from $V$-geometric ergodicity.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Theorem 15.0.1 and Chapter 15 (§15.1–§15.4), [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- R. Douc, E. Moulines, P. Priouret, and P. Soulier, *Markov Chains*, Springer (2018), Theorem 15.2.4, [DOI:10.1007/978-3-319-97704-1](https://doi.org/10.1007/978-3-319-97704-1).
