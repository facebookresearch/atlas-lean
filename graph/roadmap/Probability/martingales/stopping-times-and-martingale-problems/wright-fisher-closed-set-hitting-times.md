# Closed-set hitting times for Wright–Fisher paths on a finite horizon

Let $0<T<\infty$. On a probability space let $X$ be a Wright–Fisher process on $[0,T]$ with every path continuous and valued in $E=[0,1]$ or in the frequency simplex $E=\{x\in[0,1]^K:\sum_i x_i=1\}$ for an integer $K\ge 2$. Give $E$ its relative Euclidean topology. Write $\mathcal F^X$ for the natural filtration and $\mathcal F^{X,\mathrm{aug}}$ for its [usual augmentation on this horizon](martingales-and-martingale-problems-are-preserve.md), with the completed $\mathcal F^X_T$ at the endpoint. For each relatively closed $C\subseteq E$ set

$$\tau_{C,T}=\inf\{s\in[0,T]:X_s\in C\},\qquad \inf\varnothing=+\infty.$$

Then $\{\tau_{C,T}\le t\}\in\mathcal F^X_t\subseteq\mathcal F^{X,\mathrm{aug}}_t$ for every $0\le t\le T$. Indeed this event is a hit of $C$ on $[0,t]$, to which the closed-set hitting-time theorem applies. A first hit at $T$ counts, a path starting in $C$ has time zero, and a path missing $C$ through $T$ has time $+\infty$, not $T$. Only adaptedness and path continuity are needed, not the martingale identities.

On the interval this includes first contact with $\{0,1\}$, and exit from the **open** interval $(a,1-a)$ for $0<a<1/2$, whose complement in $E$ is $[0,a]\cup[1-a,1]$. Exit from the **closed** interval $[a,1-a]$ is instead an [open-set hitting time](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/usual-conditions-and-continuous-time-hitting-tim.md). On the simplex one may take $C$ to be a closed face, for instance $\{x\in E:x_i=0\}$ for any allele $i$. None of these stopping-time assertions implies that a hit occurs.

## Depends on

- [Filtrations, adapted processes and stopping times](filtrations-and-stopping-times.md)
- [Usual augmentation on a finite horizon](martingales-and-martingale-problems-are-preserve.md)

## Proof depends on

- [Closed-set hitting times for continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 2, §1, Proposition 1.5(a)](https://doi.org/10.1002/9780470316658). For a continuous path its image on $[0,t]$ is compact and hence closed, so contact with a closed set by $t$ is an actual hit by $t$.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), [Chapter 1, §2](https://doi.org/10.1007/978-1-4612-0949-2), on stopping times.
