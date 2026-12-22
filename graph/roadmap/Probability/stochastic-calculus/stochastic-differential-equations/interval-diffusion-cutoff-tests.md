# Cutoff tests for the drift and bracket on an interval

Let $I$ be a nonempty interval in $\mathbb R$, possibly unbounded or with one or both endpoints included. Let $a,b:I\to\mathbb R$ be continuous with $a\ge 0$. Suppose $X$ is a continuous $I$-valued process adapted to a filtration $(\mathcal F_t)$. For a twice continuously differentiable function $f$ on $\mathbb R$ put

$$
D^f_t=f(X_t)-f(X_0)-\int_0^t\left(b(X_s)f'(X_s)+\tfrac12 a(X_s)f''(X_s)\right)ds.
$$

Assume the martingale test $D^f$ is an $(\mathcal F_t)$-martingale for every $f\in C_c^2(\mathbb R)$. There is no moment assumption on $X_0$.

Let $K_n$ be increasing compact subintervals of $I$ whose interiors **relative to $I$** cover $I$. Write

$$
\tau_n=\inf\{t\ge 0:X_t\notin\operatorname{int}_I K_n\},\qquad \inf\varnothing=\infty.
$$

These are stopping times increasing to infinity almost surely. For $p(x)=x$ and $p(x)=x^2$, and any $\chi_n\in C_c^2(\mathbb R)$ equal to one on a neighborhood of $K_n$, the processes

$$
D^p_{t\wedge\tau_n}=D^{\chi_n p}_{t\wedge\tau_n}
$$

are $(\mathcal F_t)$-martingales, including when $\tau_n=0$ on part of the space. In the usual augmentation both $D^p$ are continuous local martingales, and the one for $p(x)=x$ has bracket

$$
\langle D^p\rangle_t=\int_0^t a(X_s)\,ds
$$

almost surely for all $t\ge 0$.

## Depends on

- [Martingale problems](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Martingales under the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)

## Proof depends on

- [Smooth cutoffs](../fokker-planck-equation/exists-cutoff.md)
- [Closed-set hitting times of continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Optional stopping for right-continuous martingales](../../martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [A continuous local martingale of finite variation is constant](../../martingales/quadratic-variation-of-continuous-local-martingales/finite-variation-local-martingale-is-constant.md)

## Expansion

Separate the stopped test identities at relative exits from the identification of the bracket. The former must allow a random start outside a given compact interval; the latter only needs the two compensated polynomials to be local martingales.

## Sources

- P. J. C. Spreij, [*Stochastic integration*](https://staff.fnwi.uva.nl/p.j.c.spreij/onderwijs/master/si.pdf), University of Amsterdam lecture notes, May 17, 2024, §§4.1 and 10.4, Definitions 4.1–4.2 and 10.13, (10.22)–(10.23), pp. 29 and 96–97, for localization and the compensated-test convention. The interval result with a random initial value is derived here.
