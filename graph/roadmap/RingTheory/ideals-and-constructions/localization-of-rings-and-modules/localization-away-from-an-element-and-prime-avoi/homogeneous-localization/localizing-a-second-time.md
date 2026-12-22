# The degree-zero ring away from a product as a principal localization

Let $A=\bigoplus_{n\ge0}A_n$ be a commutative ring with identity graded by the nonnegative integers. Choose $f\in A_d$ and $g\in A_e$ with $d>0$, and put $x=fg$. In the homogeneous localization $A_{(f)}$ the fraction

$$
 t=g^d/f^e
$$

has numerator and denominator of degree $de$. Under the [homomorphism from one denominator to the product](map-away-from-a-product.md) $A_{(f)}\to A_{(x)}$, the target realizes the ordinary localization of $A_{(f)}$ at the powers of $t$. The second degree $e$ is allowed to be zero. This is a statement about these ring maps, not an assertion that either structural map is injective.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.8.1(1)(e) and proof](https://stacks.math.columbia.edu/tag/01M4), the principal-localization formula for nested positive-degree charts. Taking the smaller chart at the product cancels the matching powers of $f$ in the localizing fraction. The pinned theorem assumes positive degree for $f$, not for $g$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.Away.isLocalization_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L883 "HomogeneousLocalization.Away.isLocalization_mul").
