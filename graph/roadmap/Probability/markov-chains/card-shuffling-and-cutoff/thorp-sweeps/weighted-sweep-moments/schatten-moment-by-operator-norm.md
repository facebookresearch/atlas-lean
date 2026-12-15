# Schatten moment bound by the operator norm

Let $V$ be a finite-dimensional complex Hilbert space of dimension $D$ and $A:V\to V$ a linear operator. For a real $p>0$, define its unnormalized Schatten moment by summing the $p$th powers of all singular values, including zeros and counting multiplicities. Then

$$
\|A\|_{S_p}^p = \sum_{i=1}^{D} s_i(A)^p \le D\,\|A\|_{\mathrm{op}}^p.
$$

In dimension zero the sum and the right-hand side are zero. No factor of $1/D$ is included in the moment.

## Depends on

- [Singular values of a linear map](../../../../../LinearAlgebra/matrix-decompositions/singular-values/singular-values.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

Also uses the operator norm.

## Proof depends on

- [The spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md), an alternative way to obtain the pointwise bound when $D>0$.
- [Monotonicity of real powers in the base](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow-le-rpow.md), for the monotonicity step.

The pinned proof bounds each singular value directly using a unit eigenvector of $A^*A$. The comparison then uses nonnegativity of the singular values and monotonicity of the positive real power on nonnegative numbers.

## Sources

- [Pinned Lean lemmas `schattenNorm_rpow`, `singularValue_le_norm` and `schattenMoment_le`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/SchattenBounds.lean#L29-L56). They are used in the checked [weighted-sweep result](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CubeShuffle/WeightedMoments.lean#L44-L58), whose [public check record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) lists `WeightedSweepMoments`.
