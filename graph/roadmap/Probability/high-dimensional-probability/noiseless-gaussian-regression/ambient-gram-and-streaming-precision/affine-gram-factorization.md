# Affine Gram volume factors into successive distances

Let $x_0,\ldots,x_n$ lie in a finite-dimensional real inner-product space. For $1\le i\le n$, put $v_i=x_i-x_0$ and let $L_i$ be the affine span of $x_0,\ldots,x_{i-1}$. Then

$$
\sqrt{\det(\langle v_i,v_j\rangle)_{i,j=1}^n}=\prod_{i=1}^n \operatorname{dist}(x_i,L_i).
$$

No independence assumption is made. When a point belongs to the preceding affine span its factor is zero. For $n=0$ the determinant and the empty product are both one.

## Depends on

None.

## Proof depends on

- [Gram–Schmidt diagonal identity](../../../../LinearAlgebra/matrix-decompositions/inner-gram-schmidt-eq-norm-sq.md)

## Sources

- [Determinant as the product of squared Gram–Schmidt lengths](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianRegression/Gram.lean#L68-L75)
- [Gram–Schmidt length and affine distance](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianRegression/Gram.lean#L111-L139)
- [Proposition 3.2, pp. 8–9, Gram–Schmidt step after (14)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=9) (accompanying preprint, 27 September 2026).
