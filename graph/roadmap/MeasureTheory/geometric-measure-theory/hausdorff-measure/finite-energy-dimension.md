# Hausdorff dimension from finite energy

Let $A$ be a Borel subset of $\mathbb R^n$, $n\ge 1$. Let $\mathcal M(A)$ consist of the Borel measures $\mu$ on $\mathbb R^n$ with $0<\mu(A)<\infty$ whose support is compact and contained in $A$.
For real $s>0$ define

$$
I_s(\mu)=\iint |x-y|^{-s}\,d\mu(x)\,d\mu(y),
$$

using Euclidean distance and the value $+\infty$ on the diagonal. Then

$$
\dim_H A=\sup\{s>0:\text{ some }\mu\in\mathcal M(A)\text{ has }I_s(\mu)<\infty\}.
$$

The supremum is in $[0,\infty]$ and is $0$ for an empty set of exponents.

## Depends on

- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../measures/measures-and-countable-additivity/measures/measure.md)
- [Lower Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Hausdorff dimension](hausdorff-dimension/dimension-as-a-critical-exponent.md)

## Proof depends on

- [Frostman's lemma for Borel sets](frostman-lemma.md)
- [Tonelli's theorem for iterated integrals](../../integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Separate the two directions: obtain finite energy at smaller positive exponents by integrating a ball bound, and recover a ball bound on a positive-mass restriction using the potential of a finite-energy measure.

## Sources

- P. Mattila, *Hausdorff dimension, projections, intersections, and Besicovitch sets*, survey, [arXiv:1712.09199v2](https://arxiv.org/abs/1712.09199v2) (2018), §2, p. 2, definition of $\mathcal M(A)$, energy integral and Theorem 2.2.
