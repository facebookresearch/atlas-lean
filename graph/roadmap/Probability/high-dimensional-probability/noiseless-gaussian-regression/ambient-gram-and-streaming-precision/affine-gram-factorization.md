# Square root of the Gram determinant as a product of residual lengths

Let $n$ be a natural number and let $v_0,\ldots,v_{n-1}$ lie in a real inner-product space. Write $w_i$ for their unnormalized Gram–Schmidt residuals in the given order: subtract from $v_i$ the sum of its orthogonal projections onto the lines spanned by the preceding residuals $w_j$, $j<i$. A zero residual spans the zero subspace and contributes the zero projection. Then

$$
\sqrt{\det(\langle v_i,v_j\rangle)_{i,j=0}^{n-1}}
=\prod_{i=0}^{n-1}\|w_i\|.
$$

There is no linear-independence or finite-dimensionality assumption on the space. For $n=0$ both the determinant and the product are one.

## Depends on

- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Leibniz formula for the matrix determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Gram–Schmidt diagonal identity](../../../../LinearAlgebra/matrix-decompositions/inner-gram-schmidt-eq-norm-sq.md)

## Expansion

State the determinant of the original Gram matrix as the product of squared Gram–Schmidt residual norms, including dependent and empty tuples (`det_gram_eq_prod_gramSchmidt`). The diagonal inner-product identity linked above does not state that determinant formula.

## Sources

- [`OAI.NoiselessRegression.sqrt_det_gram`, `GaussianRegression/ReplicaMoments.lean`, lines 179–183](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/ReplicaMoments.lean#L179-L183).
- [Determinant as the product of squared Gram–Schmidt lengths](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Gram.lean#L68-L75).
