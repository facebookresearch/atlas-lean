# Hitting times of open sets by right-continuous processes in a metric space

Let $(\mathcal F_t)_{t\ge0}$ be a [filtration](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) on a measurable space $(\Omega,\mathcal F)$, let $(E,d)$ be a metric space with its Borel $\sigma$-algebra, and let $X=(X_t)_{t\ge0}$ be an $(\mathcal F_t)$-adapted process with values in $E$ whose paths $t\mapsto X_t(\omega)$ are right-continuous for every $\omega\in\Omega$. For an open set $O\subseteq E$ let

$$\tau_O(\omega)=\inf\{t\ge0:X_t(\omega)\in O\}\qquad(\inf\varnothing=+\infty).$$

Then $\{\tau_O<t\}=\bigcup_{s\in\mathbb Q\cap[0,t)}\{X_s\in O\}\in\mathcal F_t$ for every $t>0$, and $\{\tau_O<0\}=\varnothing$. Thus $\tau_O$ is an optional time. If the filtration is right-continuous, meaning $\mathcal F_t=\bigcap_{u>t}\mathcal F_u$ for every $t\ge0$, then $\tau_O$ is an $(\mathcal F_t)$-stopping time: $\{\tau_O\le t\}\in\mathcal F_t$ for every $t\ge0$. For $O=\varnothing$, $\tau_O=+\infty$ and every set $\{\tau_O<t\}$ is empty.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Optional times are stopping times for a right-continuous filtration](../../../martingales/stopping-times-and-martingale-problems/optional-times-are-stopping-times-for-right-cont.md)

## Related topics

- [Hitting times of open sets by right-continuous adapted processes](open-set-hitting-times-of-right-continuous-proc.md) (real-valued case under a null-set assumption)

## Sources

- C. R. Shalizi with A. Kontorovich, *Almost None of the Theory of Stochastic Processes*, Carnegie Mellon University, version 0.1.1 (3 July 2010), Definitions 56–57 (p. 39), Definition 59, (6.4) (p. 40), and Proposition 64(3) (p. 41). The proposition gives $\{\tau_O<t\}\in\mathcal F_t$ for topological state spaces and calls this property weak optionality. Formula (6.4) takes the infimum over positive times.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 1.2 (stopping times and optional times) (not read; unverified).
  The state space fixed in Sec. 1.1, p. 1, is $\mathbb R^d$ with its Borel $\sigma$-algebra.
