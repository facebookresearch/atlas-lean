# Hitting times of open sets by right-continuous processes in a metric space

I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), Sec. 1.2 (not read; unverified), state the following: let $(\mathcal F_t)_{t\ge0}$ be a [filtration](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) on a measurable space $\Omega$, let $(E,d)$ be a metric space with its Borel $\sigma$-algebra, and let $X=(X_t)_{t\ge0}$ be an $(\mathcal F_t)$-adapted process with values in $E$ whose paths $t\mapsto X_t(\omega)$ are right-continuous for every $\omega\in\Omega$. For an open set $O\subseteq E$ let $\tau_O(\omega)=\inf\{t\ge0:X_t(\omega)\in O\}$ ($\inf\varnothing=+\infty$). Then $\{\tau_O<t\}=\bigcup_{s\in\mathbb Q\cap[0,t)}\{X_s\in O\}\in\mathcal F_t$ for every $t>0$, so $\tau_O$ is an optional time, and $\tau_O$ is an $(\mathcal F_t)$-stopping time if the filtration is right-continuous. For $O=\varnothing$, $\tau_O=+\infty$ and every set $\{\tau_O<t\}$ is empty.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Expansion

A good expansion cites a settled source stating this result for processes with values in a metric space, or narrows the statement to what such a source states, and checks the generality in which Karatzas and Shreve state it. The real-valued case, under its source's standing assumption on null sets, is [hitting times of open sets by right-continuous adapted processes](open-set-hitting-times-of-right-continuous-proc.md). The step from optional times to stopping times is [optional times are stopping times for a right-continuous filtration](../../../martingales/stopping-times-and-martingale-problems/optional-times-are-stopping-times-for-right-cont.md).

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 1.2 (stopping times and optional times) (not read; unverified).
