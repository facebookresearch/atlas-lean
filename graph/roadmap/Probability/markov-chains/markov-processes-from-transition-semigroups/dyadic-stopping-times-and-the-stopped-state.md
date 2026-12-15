# Dyadic approximation from the right and measurability of the stopped state

Let $(\Omega,\mathcal A,\mathbb P)$ carry a filtration $(\mathcal F_s)_{s\ge0}$, and put $\mathcal G_s=\mathcal F_{s+}=\bigcap_{v>s}\mathcal F_v$. Let $\tau:\Omega\to[0,\infty]$ be a stopping time for $\mathcal G$. For $n\ge1$ put $h_n=2^{-n}$. On $\{\tau<\infty\}$ take the **next** grid point $\tau_n=h_n(\lfloor\tau/h_n\rfloor+1)$, even when $\tau$ is on the grid; on $\{\tau=\infty\}$ put $\tau_n=\infty$.

Each $\tau_n$ is a countably valued stopping time even for $\mathcal F$, and $\tau_n\downarrow\tau$. Furthermore $\mathcal G_\tau\subseteq\mathcal G_{\tau_n}$, where $\mathcal G_\rho$ consists of the events $A\in\mathcal A$ such that $A\cap\{\rho\le s\}\in\mathcal G_s$ for all $s\ge0$. If $X$ is a $\mathcal G$-adapted process with right-continuous paths in a nonempty separable metric space $E$ with its Borel σ-algebra, then $X_\tau$ is $\mathcal G_\tau$-measurable, taking a fixed state on $\{\tau=\infty\}$.

## Depends on

- [Filtrations, right-limit filtrations, and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Measurability by inverse images](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof

For $q=h_n\lfloor s/h_n\rfloor$ the event $\{\tau_n\le s\}$ equals $\{\tau<q\}$. For $q>0$ this is the union of $\{\tau\le r\}$ over nonnegative rational $r<q$, and $\mathcal G_r\subseteq\mathcal F_q$. For $q=0$ the event is empty. Nested grids and the bound $0<\tau_n-\tau\le h_n$ at finite times give the monotone limit. Since $\tau\le\tau_n$, testing an event in $\mathcal G_\tau$ on $\{\tau_n\le s\}\subseteq\{\tau\le s\}$ gives the claimed inclusion.

Right continuity and adaptedness make $X$ progressive for $\mathcal G$. For each $s\ge0$, the map $\omega\mapsto(\tau(\omega)\wedge s,\omega)$ is measurable from $(\Omega,\mathcal G_s)$ to $[0,s]\times\Omega$ with the product σ-algebra $\mathcal B([0,s])\otimes\mathcal G_s$. Composing it with the restriction of $X$ gives a $\mathcal G_s$-measurable $X_{\tau\wedge s}$. On $\{\tau\le s\}$ this equals $X_\tau$, which gives the stopped σ-algebra test of Proposition 1.4(d).

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Ch. 2, §1, Propositions 1.3 (nested partitions) and 1.4(c)–(d) (ordering of stopped σ-algebras and measurability of the stopped state). The discussion of progressiveness in the same section applies to right-continuous adapted processes.
