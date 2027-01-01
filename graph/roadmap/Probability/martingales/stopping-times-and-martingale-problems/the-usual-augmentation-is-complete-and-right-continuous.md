# The usual augmentation is complete and right-continuous

Let $(\mathcal F_t)_{t \in [0,T]}$ be a filtration on a probability space $(\Omega, \mathcal A, P)$, let $\mathcal N$ be the $P$-null sets, the subsets of sets $A\in\mathcal A$ with $P(A)=0$, and let $\bar{\mathcal A}$ be the [completion](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md) of $\mathcal A$ for $P$, which contains $\mathcal A$ and $\mathcal N$. Put $\mathcal F^P_t = \sigma(\mathcal F_t \cup \mathcal N)$, and let $\mathcal F^{\mathrm{aug}}_t = \bigcap_{u \in (t,T]} \mathcal F^P_u$ for $t < T$ and $\mathcal F^{\mathrm{aug}}_T = \mathcal F^P_T$. Then $(\mathcal F^{\mathrm{aug}}_t)$ is a filtration on $\Omega$ with the $\sigma$-algebra $\bar{\mathcal A}$ and the completed measure, every $\mathcal F^{\mathrm{aug}}_t$ contains $\mathcal N$ and $\mathcal F_t$, and

$$
\mathcal F^{\mathrm{aug}}_t = \bigcap_{u \in (t,T]} \mathcal F^{\mathrm{aug}}_u \qquad (t < T).
$$

## Depends on

- [Filtrations and stopping times](filtrations-and-stopping-times.md)
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)

## Proof depends on

None.

## Expansion

A good expansion starts by checking the definition of the augmentation against the source below, with its treatment of the terminal time $T$, and giving the locator there.
What remains is one identity between intersections over $(t,T]$, for a family of $\sigma$-algebras that increases with the index.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Chapter 1, the usual augmentation, for the definition (not read; unverified). The lemma is derived here.
