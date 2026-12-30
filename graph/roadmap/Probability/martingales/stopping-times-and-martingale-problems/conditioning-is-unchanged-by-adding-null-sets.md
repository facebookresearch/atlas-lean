# Conditioning is unchanged by adding null sets

Let $(\Omega, \mathcal A, P)$ be a probability space, let $\mathcal N$ be the $P$-null sets (the subsets of sets $A \in \mathcal A$ with $P(A) = 0$), and extend $P$ to the completion of $\mathcal A$. For a sub-$\sigma$-algebra $\mathcal G \subseteq \mathcal A$ and an integrable random variable $Y$,

$$
\mathbb E\bigl[Y \mid \sigma(\mathcal G \cup \mathcal N)\bigr] = \mathbb E[Y \mid \mathcal G] \quad \text{almost surely.}
$$

## Depends on

- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)

## Proof depends on

None.

## Expansion

A good expansion starts by looking for the statement in the source below and giving its locator there. It then has a page for the description of
$\sigma(\mathcal G\cup\mathcal N)$ as the sets that differ from a set of $\mathcal G$ by a null set.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Chapter 1, the usual augmentation of filtrations, for the setting (not read; unverified). The lemma is derived here.
