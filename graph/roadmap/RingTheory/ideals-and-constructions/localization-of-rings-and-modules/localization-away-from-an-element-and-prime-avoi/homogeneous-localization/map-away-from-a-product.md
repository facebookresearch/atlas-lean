# Passing from one denominator to a product with a homogeneous factor

Let $A=\bigoplus_{i\in D}A_i$ be an internally graded commutative ring with identity, where $D$ is a commutative additive monoid with decidable equality. Let $f\in A$, let $g\in A_e$ be homogeneous, and put $x=fg$. For $h\in A$ write $A_{(h)}$ for the homogeneous localization at the submonoid of powers of $h$: a representative must have numerator and denominator in a common component. There is a unital ring homomorphism $A_{(f)}\to A_{(x)}$ given by the restriction of $A[1/f]\to A[1/x]$. In the ordinary localization it sends a representative $a/f^n$ to $(ag^n)/x^n$. Only $g$ is required to lie in a specified homogeneous component; no positivity condition on $e$ or homogeneity assumption on $f$ is imposed.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.8.1(1)(c)–(d) and proof](https://stacks.math.columbia.edu/tag/01M4), the compatible maps on ordinary and degree-zero localizations for inclusions of positive-degree standard opens. The pinned product map needs only the indicated factor to be homogeneous.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.awayMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L821 "HomogeneousLocalization.awayMap").
