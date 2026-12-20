# Hitting times of open sets by right-continuous adapted processes

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space and $(\mathcal F_t)_{t\ge0}$ a [filtration](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) of sub-$\sigma$-algebras of $\mathcal F$ such that $\mathcal F_0$ contains every subset of every $A\in\mathcal F$ with $\mathbb P(A)=0$. Let $X=(X_t)_{t\ge0}$ be a real-valued $(\mathcal F_t)$-adapted process whose paths $t\mapsto X_t(\omega)$ are right-continuous for every $\omega\in\Omega$. For an open set $B\subseteq\mathbb R$ let

$$\tau_B(\omega)=\inf\{t\ge0:X_t(\omega)\in B\}\qquad(\inf\varnothing=+\infty).$$

Then for every $t>0$

$$\{\tau_B<t\}=\bigcup_{s\in\mathbb Q\cap[0,t)}\{X_s\in B\},$$

while $\{\tau_B<0\}=\varnothing$; hence $\{\tau_B<t\}\in\mathcal F_t$ for every $t\ge0$. Equivalently, $\tau_B$ is an optional time: $\{\tau_B\le t\}\in\mathcal F_{t+}=\bigcap_{u>t}\mathcal F_u$ for every $t\ge0$. If the filtration is right-continuous, $\mathcal F_t=\mathcal F_{t+}$ for every $t\ge0$, then $\tau_B$ is an $(\mathcal F_t)$-stopping time. This applies in particular to processes with continuous paths. For $B=\varnothing$, $\tau_B=+\infty$ and all these events are empty.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Optional times are stopping times for a right-continuous filtration](../../../martingales/stopping-times-and-martingale-problems/optional-times-are-stopping-times-for-right-cont.md)

## Remarks

The source's claims beyond the statement above. Every $(\mathcal F_t)$-stopping time is an optional time (Dembo, p. 315). Right-continuity of the filtration cannot be dropped, even for continuous paths: on $\Omega=\{-1,1\}$ with the uniform probability, the process $X_t(\omega)=\omega t$ has continuous paths, and its canonical filtration $\mathcal F^X_t=\sigma(X_s:0\le s\le t)$ has $\mathcal F^X_0=\{\varnothing,\Omega\}$ and $\mathcal F^X_t=2^\Omega$ for $t>0$, so it is not right-continuous at $0$; for $B=(0,\infty)$, $\tau_B(1)=0$ and $\tau_B(-1)=+\infty$, so $\{\tau_B\le0\}=\{1\}\notin\mathcal F^X_0$ and $\tau_B$ is not an $(\mathcal F^X_t)$-stopping time (Dembo, Examples 9.1.6 and 9.1.14).

Other pages state these related results. For closed sets and continuous paths no condition on the filtration is needed: see [hitting times of closed sets by continuous adapted processes](hitting-times-of-closed-sets-by-continuous-adapt.md).

## Sources

- A. Dembo, *Probability Theory: STAT310/MATH230*, lecture notes, Department of Mathematics, Stanford University, version of April 15, 2021, <https://adembo.su.domains/stat-310b/lnotes.pdf>, Section 9.1: Definitions 9.1.1, 9.1.2, 9.1.4 and 9.1.9 (filtrations, adapted processes, right-continuous filtrations, stopping times and optional times, pp. 313 and 315), the standing assumption of Remark 9.1.3 on null sets (p. 313), the remark after Definition 9.1.9 that the two notions coincide for right-continuous filtrations (p. 315), Exercise 9.1.10(a) (the characterization by $\{\tau<t\}$, p. 315), Proposition 9.1.15 and its proof, identity (9.1.1) (p. 317), and Examples 9.1.6 and 9.1.14 (pp. 314 and 317).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Sec. 1.2 (stopping times and optional times) (not read; unverified).
