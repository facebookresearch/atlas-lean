# Geometric Foster–Lyapunov drift condition

A Markov kernel $P$ satisfies a geometric Foster–Lyapunov drift condition if a measurable Lyapunov function $V \ge 1$ contracts multiplicatively by $\lambda < 1$ outside a small or petite set $C$, controlling excursions into the tails of the state space.

Let $P$ be a Markov transition kernel on a measurable space $(\mathcal{X}, \mathcal{B})$. A measurable function $V : \mathcal{X} \to [1, \infty)$ satisfies the **geometric Foster–Lyapunov drift condition** (condition $\mathrm{V4}$) toward a measurable set $C \in \mathcal{B}$ if there exist constants $\lambda \in [0, 1)$ and $b \in [0, \infty)$ such that

$$
PV(x) := \int_{\mathcal{X}} V(y) \, P(x, dy) \le \lambda V(x) + b \, \mathbf{1}_C(x) \qquad \text{for all } x \in \mathcal{X}.
$$

Equivalently, in additive form with $\beta = 1 - \lambda \in (0, 1]$, $\Delta V(x) := PV(x) - V(x) \le -\beta V(x) + b \, \mathbf{1}_C(x)$. For quantitative total-variation bounds, the drift condition is paired with a minorization condition on $C$ (or on a sublevel set $\{x : V(x) \le R\}$ with $R > 2b / (1 - \lambda)$ when written as $PV \le \lambda V + b$ everywhere on $\mathcal{X}$). For any function $f : \mathcal{X} \to \mathbb{R}$, the associated $V$-norm is $\|f\|_V := \sup_{x \in \mathcal{X}} |f(x)| / V(x)$, and for a signed measure $\xi$ on $(\mathcal{X}, \mathcal{B})$, $\|\xi\|_V := \sup_{|f| \le V} |\int f \, d\xi| = \int V \, d|\xi|$.

## Depends on

- [Foster's recurrence criterion](../../foster-s-recurrence-criterion.md)
- [Drift recursion bound for expectations along the chain](../../drift-and-hitting-bounds-for-iterated-random-map/lintegral-run-le-geom.md)
- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)

## Proof depends on

- [Foster's recurrence criterion](../../foster-s-recurrence-criterion.md)
- [Drift recursion bound for expectations along the chain](../../drift-and-hitting-bounds-for-iterated-random-map/lintegral-run-le-geom.md)
- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd ed., Cambridge University Press (2009), Chapter 15, §15.2, [DOI:10.1017/CBO9780511626630](https://doi.org/10.1017/CBO9780511626630).
- M. Hairer and J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*, in Seminar on Stochastic Analysis, Random Fields and Applications VI, Progress in Probability 63, Birkhäuser (2011), 109–117, Assumption 1, [DOI:10.1007/978-3-0348-0021-1_7](https://doi.org/10.1007/978-3-0348-0021-1_7).
