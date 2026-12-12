# A translated Gram–Schmidt residual equals an affine distance

Let $E$ be a finite-dimensional real inner-product space. Take an anchor $a\in E$, a list $x_0,\ldots,x_{n-1}$ in $E$, and an index $0\le j<n$. Apply the unnormalized Gram–Schmidt process to $v_i=x_i-a$: each residual $w_i$ is $v_i$ minus the sum of its orthogonal projections onto the lines of the earlier residuals, with the projection onto a zero line set to zero. Let

$$
L_j=a+\operatorname{span}_{\mathbb R}\{x_i-a:0\le i<j\}.
$$

Then $\|w_j\|=\operatorname{dist}(x_j,L_j)$, where distance is the infimum over points of $L_j$. No independence assumption is made. For $j=0$ the span is the zero subspace and $L_0=\{a\}$.

## Depends on

- [Finite dimensionality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Orthogonality of a projection residual to its subspace](../../../../Analysis/approximation-theory/sparse-recovery-by-orthogonal-matching-pursuit/inner-sub-star-projection-eq-zero.md)

## Expansion

Record the identification of the Gram–Schmidt residual norm with distance to the preceding linear span and the translation identity for distance to an affine subspace. The two prerequisites are `norm_gramSchmidt_eq_infDist` and `infDist_affine_mk'` in the source below.

## Sources

- [`OAI.NoiselessRegression.norm_gramSchmidt_sub_eq_affine_infDist`, `GaussianRegression/Gram.lean`, lines 132–136](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Gram.lean#L132-L136), with the finite-dimensional setting at lines 78–80 and the two prerequisites at lines 111–130.
