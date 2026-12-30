# Conditional expectation as an orthogonal projection

Let $(\Omega,\mathcal A,P)$ be a probability space, $\mathcal F$ a sub-σ-algebra of
$\mathcal A$, and $Y$ a square-integrable real random variable. Identify random
variables equal almost surely in $L^2(P)$, with inner product
$\langle U,V\rangle=E[UV]$. Write $L^2(\mathcal F)$ for the subspace of classes
with an $\mathcal F$-measurable representative.

This subspace is closed, and the class of $E[Y\mid\mathcal F]$ is the orthogonal
projection of $Y$ onto it. In particular,
$Y-E[Y\mid\mathcal F]\in L^2(\mathcal F)^\perp$.
Equivalently, the conditional mean is the unique class minimizing
$E[(Y-Z)^2]$ over $Z\in L^2(\mathcal F)$.

## Depends on

- [Probability measure](../../probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lp classes with a strongly measurable representative](../lp-classes-measurable-for-a-specified-sigma-alge/lp-classes-with-a-strongly-measurable-representa.md)
- [Integrating the pointwise inner product](../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md)
- [Closed submodule of a module equipped with a topology](../../../../Topology/topological-modules/closed-linear-subspace.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)

## Proof depends on

- [A convex function of a conditional mean](../../conditional-jensen-inequality/a-convex-function-of-a-conditional-mean.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Orthogonality of the conditional-expectation residual](../conditional-expectation-as-the-best-predictor/integral-sub-cond-exp-mul-eq-zero.md)
- [The conditional mean minimizes the expected squared error](../conditional-expectation-as-the-best-predictor/integral-sq-sub-cond-exp-le.md)
- [Almost-everywhere uniqueness of the MMSE predictor](../ae-eq-cond-exp-of-integral-sq-sub-le.md)

## Expansion

Check the projection statement against the cited theorem and remark. Verify
closedness of the subspace, square integrability of the conditional mean, and
uniqueness up to null sets.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., Theorem 4.1.15 and the remark after it: for $EX^2 < \infty$, $E(X \mid \mathcal F)$ minimizes $E(X - Y)^2$ over $\mathcal F$-measurable $Y$ and is the projection of $X$ onto $L^2(\mathcal F)$ (p. 213 of the author's January 2019 PDF).

The argument for closedness in the space of equivalence classes is derived here.
