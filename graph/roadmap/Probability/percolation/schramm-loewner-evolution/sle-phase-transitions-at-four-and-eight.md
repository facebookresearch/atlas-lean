# Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$

The chordal $\mathrm{SLE}_\kappa$ trace undergoes sharp topological phase transitions at $\kappa = 4$ and $\kappa = 8$: simple for $0 \le \kappa \le 4$, self-touching for $4 < \kappa < 8$, and space-filling for $\kappa \ge 8$.

Let $\gamma : [0, \infty) \to \overline{\mathbb{H}}$ be the chordal $\mathrm{SLE}_\kappa$ trace for $\kappa > 0$. For any boundary point $x \in \mathbb{R} \setminus \{0\}$, the rescaled real flow $X_t = (g_t(x) - W_t) / \sqrt{\kappa}$ obeys the Bessel SDE $dX_t = dB_t + \frac{2/\kappa}{X_t}\, dt$ of effective dimension $\delta(\kappa) = 1 + 4/\kappa$, yielding three almost-sure topological regimes:

1. **Simple curve phase ($0 < \kappa \le 4$, $\delta \ge 2$):** almost surely, $\gamma$ is a simple (injective) curve with $\gamma((0, \infty)) \subset \mathbb{H}$ and $K_t = \gamma([0, t])$ for all $t \ge 0$.

2. **Self-touching phase ($4 < \kappa < 8$, $3/2 < \delta < 2$):** almost surely, $\gamma$ has double points, hits $\mathbb{R}$ arbitrarily far from $0$, swallows every point of $\mathbb{H}$ in finite time ($\bigcup_{t \ge 0} K_t = \overline{\mathbb{H}}$), yet $\gamma([0, \infty))$ has Lebesgue measure zero and misses any fixed interior point $z \in \mathbb{H}$ almost surely.

3. **Space-filling phase ($\kappa \ge 8$, $1 < \delta \le 3/2$):** almost surely, $\gamma$ is a non-self-crossing space-filling curve with $\gamma([0, \infty)) = \overline{\mathbb{H}}$.

## Depends on

- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](rohde-schramm-existence-of-sle-trace.md)

## Proof depends on

- [Strong Markov property of Brownian motion](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](schramm-conformal-invariance-domain-markov-characterization.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](rohde-schramm-existence-of-sle-trace.md)

## Sources

- S. Rohde and O. Schramm, *Basic properties of SLE*, Ann. of Math. (2) 161 (2005), 883–924, Theorem 6.1, Theorem 6.4 and Corollary 7.4, [Annals](https://doi.org/10.4007/annals.2005.161.883).
- G. F. Lawler, *Conformally Invariant Processes in the Plane*, Mathematical Surveys and Monographs 114, American Mathematical Society (2005), [AMS](https://doi.org/10.1090/surv/114), Chapter 6, Section 6.2 and Theorem 6.17.
- G. F. Lawler, O. Schramm, and W. Werner, *Conformal invariance of planar loop-erased random walks and uniform spanning trees*, Ann. Probab. 32 (2004), 939–995, [Project Euclid](https://doi.org/10.1214/aop/1079021469), Theorem 4.7 ($\kappa = 8$).
