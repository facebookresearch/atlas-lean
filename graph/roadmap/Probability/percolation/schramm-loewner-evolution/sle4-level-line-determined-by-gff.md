# The Gaussian free field determines its SLE4 level line

Let $h$ be the continuum GFF on $\mathbb H$ with boundary values $-\pi/2$ on the negative real axis and $+\pi/2$ on the positive real axis in the $\frac{1}{2\pi}\int \nabla f\cdot\nabla g$ Dirichlet normalization. Suppose that the pair of $h$ with a chordal $\mathrm{SLE}_4$ Loewner driver $W$ has the [conditional GFF law](sle4-conditional-gff-coupling.md) for every fixed deterministic time. Then the conditional law of the entire driver given $h$ is almost surely a point mass. In particular, the driver and the capacity-parametrized level line are almost surely measurable functions of $h$. Moreover, the coupling with this conformal Markov property is unique in law.

The level line here is a curve obtained from the field as a random distribution; it is not the zero set of a pointwise-defined field.

## Depends on

- [Conditional GFF law along chordal SLE4](sle4-conditional-gff-coupling.md).
- [Local sets of the continuum Gaussian free field](continuum-gff-local-sets.md).
- [Chordal Schramm–Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-chordal-sle.md).

## Proof depends on

- [Conditional GFF law along chordal SLE4](sle4-conditional-gff-coupling.md), including the local-set property for stopped initial segments.
- [Conformal invariance of the continuum GFF](../../random-fields/gaussian-free-field/continuum-gff-conformal-invariance.md).
- [Phase transitions of chordal SLE](sle-phase-transitions-at-four-and-eight.md), for simplicity at $\kappa=4$.

## Proof

The proof compares a forward curve sampled conditionally on $h$ with a reverse curve sampled using the conformal involution $z\mapsto -1/z$ and the sign-reversed pullback field. The two drivers are chosen independently given $h$. The local-set decomposition and the conformal Markov characterization show that, when the forward curve first meets a fixed initial segment of the reverse curve, it meets that segment's tip. Applying this at a countable dense set of times and using the symmetric comparison identifies the two simple traces with opposite orientations. The reverse curve thus determines the forward driver once $h$ and the reverse sample are given, and conditional independence implies that the driver is already determined given $h$ alone. The identification of the joint law with the coupling from Theorem 1.2 is a separate conclusion.

## Expansion

Separate the marginal characterization (Lemma 2.8), which derives the SLE4 driving law and the boundary magnitude from the fixed-time conformal Markov property, from the construction of a coupling with that property. Break down the rule for the conditionally independent union of two local sets (Lemma 3.10) and its boundary behavior for connected local sets (Lemma 3.11). Use those results in the forward/reverse comparison; do not infer uniqueness in law just from the conditional point-mass assertion for a single coupling.

## Sources

- O. Schramm and S. Sheffield, [*A contour line of the continuum Gaussian free field*](https://doi.org/10.1007/s00440-012-0449-9), *Probability Theory and Related Fields* 157 (2013), 47–80. [Author manuscript](https://arxiv.org/abs/1008.2447v1), §1.4, Theorem 1.3, conclusions 3 and 4, and §5, proof of Theorem 1.3, for field measurability and uniqueness in law.
