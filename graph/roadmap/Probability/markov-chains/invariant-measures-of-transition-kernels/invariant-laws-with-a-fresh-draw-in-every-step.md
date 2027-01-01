# Invariant laws with a fresh draw in every step

Let $A$ and $S$ be measurable spaces, let $\pi$ be a probability measure on $S$, and let $g:A\times S\to A$ be measurable. Consider two Markov kernels. The kernel $P$ on $A$ and the kernel $Q$ on $A\times S$ are given by

$$
P(a,D)=\pi(\{s\in S:g(a,s)\in D\}),\qquad Q((a,s),B)=\pi(\{j\in S:(g(a,s),j)\in B\})
$$

for measurable $D\subseteq A$ and $B\subseteq A\times S$. So $Q$ moves the first coordinate by $g$, and it replaces the second one by an independent draw from $\pi$. Then:

1. If $\nu$ is an [invariant](applying-one-transition-leaves-the-measure-uncha.md) probability measure of $P$, then $\nu\times\pi$ is an invariant probability measure of $Q$.
2. If $\mu$ is an invariant probability measure of $Q$, then $\mu=\nu\times\pi$, where $\nu$ is the law of the first coordinate under $\mu$, and $\nu$ is an invariant probability measure of $P$.

So $\nu\mapsto\nu\times\pi$ is a bijection between the invariant probability measures of $P$ and those of $Q$. In particular $P$ has one if and only if $Q$ has one. No moment condition is assumed, and no condition on the measurable spaces $A$ and $S$.

## Depends on

- [Applying one transition leaves the measure unchanged](applying-one-transition-leaves-the-measure-uncha.md)

## Proof depends on

- [Measurability of vertical section measures](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/vertical-section-measures.md), for the measurability of $P(\cdot,D)$ and $Q(\cdot,B)$
- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md), for the laws after one step

## Expansion

Find a place in a textbook on Markov chains or on random iterated maps for the statement, and cite it with an exact locator.

## Sources

- The statement and its proof are derived here.
