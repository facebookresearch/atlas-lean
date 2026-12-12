# Two-component beta-latitude domination for a rotated subsphere

The law of a unit vector from a smaller subspace rotated in a complementary subspace is dominated by the sum of ambient sphere probability and a beta-latitude law, with factor $2^{\dim E}$.

Let $E$ be a finite-dimensional real inner-product space with its Borel measurable structure. Take nested linear subspaces $V\subseteq N\subseteq E$ with $1\le v<n<D$, where $v=\dim V$, $n=\dim N$, and $D=\dim E$. Fix any unit vector $e\in V$. Write $\sigma_F$ for normalized sphere volume of a subspace $F$, viewed as an ambient probability measure by inclusion in $E$. For a subspace $F$, a Haar orthogonal means an element drawn from normalized Haar probability of its full orthogonal group.

Define $\lambda_{V,N}$ by drawing $X\sim\sigma_N$ and independently a Haar orthogonal on $V^\perp$, then extending the orthogonal by the identity on $V$ and applying it to $X$. Define $\lambda_{\rm lat}$ by independent draws

$$
b\sim\operatorname{Beta}\bigl((n-v)/2,(D-n)/2\bigr),\qquad Z\sim\sigma_{e^\perp},\qquad U\ \text{Haar on }O(V).
$$

Extend $U$ by the identity on $V^\perp$ and apply it to $\sqrt{1-b}\,e+\sqrt b\,Z$. The resulting law is $\lambda_{\rm lat}$, and the following is an inequality of measures on $E$:

$$
\lambda_{V,N}\le 2^D(\sigma_E+\lambda_{\rm lat}).
$$

The inequalities on dimensions are strict. This is the nondegenerate part of the mixture theorem; the zero fixed subspace and full ambient sampling space have separate boundary laws.

## Expansion

State the classification of block-orthogonally invariant laws by squared complementary projection, the three beta marginals including the rank-one latitude case, and scalar two-component beta domination. The two shared-rotation boundary laws are separate identities, not substitutes for the density comparison.

## Depends on

- [Beta density](../../../distributions/continuous/beta-distribution/beta-pdfreal-mul-pow.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Measurable space](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

None listed.

## Sources

- [Pinned solution: `OAI.SubsphereCurrent.Mixture.directionLaw_domination`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L203-L282); [packaging as `mixture_estimate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Subsphere/Mixture/Domination.lean#L384-L394).
- [Normalized Haar, orthogonal block action, and the exact direction and latitude laws](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean#L347-L417).
