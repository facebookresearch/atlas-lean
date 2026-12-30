# Martingales and martingale problems are preserved by the usual augmentation

Let $(\Omega,\mathcal A,P)$ be a probability space, $T>0$ and $(\mathcal F_t)_{t\in[0,T]}$ a [filtration](filtrations-and-stopping-times.md). Let $\mathcal N$ be the $P$-null sets, the subsets of sets $A\in\mathcal A$ with $P(A)=0$, and let $\mathcal F^P_t=\sigma(\mathcal F_t\cup\mathcal N)$. The usual augmentation is

$$\mathcal F^{\mathrm{aug}}_t=\bigcap_{u\in(t,T]}\mathcal F^P_u\quad(t<T),\qquad\mathcal F^{\mathrm{aug}}_T=\mathcal F^P_T,$$

so no right limit is taken at the terminal time. Then:

1. Every $(\mathcal F_t)$-martingale $(M_t)_{t\in[0,T]}$ with right-continuous paths is an $(\mathcal F^{\mathrm{aug}}_t)$-martingale. Completion changes no conditional expectation, and for $s<t\le T$, $\mathbb E[M_t\mid\mathcal F^{\mathrm{aug}}_s]=\lim_n\mathbb E[M_t\mid\mathcal F^P_{s+1/n}]=\lim_nM_{s+1/n}=M_s$ by backward martingale convergence in $L^1$ and right-continuity.
2. Consequently, if a process $X$ with continuous paths solves the [martingale problem](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md) for $(A,\mu)$ with respect to $(\mathcal F_t)$ on $[0,T]$, and every pair $(f,Af)$ used is bounded and continuous, then $X$ solves the same martingale problem with respect to $(\mathcal F^{\mathrm{aug}}_t)$.
3. For a continuous $(\mathcal F_t)$-adapted process with values in a metric space, hitting times of closed sets are $(\mathcal F_t)$-stopping times and hence $(\mathcal F^{\mathrm{aug}}_t)$-stopping times, and hitting times of open sets are $(\mathcal F^{\mathrm{aug}}_t)$-stopping times, by [hitting times of closed sets by continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md) and [hitting times of open sets by right-continuous processes in a metric space](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-in-metric-spaces.md), since $(\mathcal F^{\mathrm{aug}}_t)$ is complete and right-continuous.

## Depends on

- [Filtrations and stopping times](filtrations-and-stopping-times.md)
- [Martingale problems (generic definition)](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Hitting times of open sets by right-continuous processes in a metric space](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-in-metric-spaces.md)

## Proof depends on

- [Events in the ambient null augmentation](events-in-the-ambient-null-augmentation.md), identifying $\mathcal F_t^P$ with the events that agree almost surely with an event of $\mathcal F_t$.
- [Conditional Bayes formula under an absolutely continuous change of measure](../../foundations/conditional-expectation-and-conditioning/cond-exp-bayes-density.md), using its augmentation clause with both laws equal to the completed ambient probability and the filtration constant at $\mathcal F_t$.
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md), to pass from the selected versions to arbitrary versions up to almost-sure equality within each conditioning field.
- [Lévy's downward theorem, almost sure convergence](../backwards-martingales-and-l-vy-s-downward-theore/levy-downward-ae.md)
- [Lévy's downward theorem in L¹](../backwards-martingales-and-l-vy-s-downward-theore/levy-downward-tendsto-e-lp-norm-one.md)
- [The usual augmentation is complete and right-continuous](the-usual-augmentation-is-complete-and-right-continuous.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Hitting times of open sets by right-continuous processes in a metric space](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-in-metric-spaces.md)

## Expansion

A good expansion starts by looking for the three items in the two books below and giving the exact places. It then gives each item a page that deduces it from the
pages listed above, item 3 with the filtration and the process extended as constants after $T$, and records two checks:

- an example of a martingale without right-continuous paths for which $\mathbb E[M_t\mid\mathcal F_{s+}]=M_s$ fails;
- the terminal time: for a filtration that jumps exactly at $T$, $\mathcal F^{\mathrm{aug}}_T$ is the completed $\mathcal F_T$, with no intersection over $u>T$.

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren 293, Springer, 1999, <https://link.springer.com/book/10.1007/978-3-662-06400-9>, augmentation and martingales (topic) (not read; unverified).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, usual augmentation of filtrations (Ch. 1, topic) (not read; unverified).
- The three items are derived here from the pages listed above.
