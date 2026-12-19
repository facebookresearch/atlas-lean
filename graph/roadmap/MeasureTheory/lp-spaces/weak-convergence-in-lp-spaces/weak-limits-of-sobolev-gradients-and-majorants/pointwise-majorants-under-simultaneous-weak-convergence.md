# Pointwise majorants under simultaneous weak convergence

Let $\Omega\subseteq\mathbb R^n$ be open, $1<p<\infty$, and $m\ge1$ an integer. Suppose $F_i\rightharpoonup F$ in $L^p(\Omega;\mathbb R^m)$ and $g_i\rightharpoonup g$ in real $L^p(\Omega)$. If for each $i$ the inequality $|F_i(x)|_2\le g_i(x)$ holds for Lebesgue-almost every $x\in\Omega$, then

$$
|F(x)|_2\le g(x)\qquad\text{for Lebesgue-almost every }x\in\Omega.
$$

Here $|\cdot|_2$ is the Euclidean length of a vector at a point, not the norm of a function.

For $m$ real components the $L^p$ product norm is $(\sum_{j=1}^m\|F_j\|_{L^p(\Omega)}^p)^{1/p}$. Weak convergence tests the components by pairing against arrays in $L^{p'}(\Omega;\mathbb R^m)$, where $p'=p/(p-1)$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../../duality-of-lp-spaces/dual-lp-interior.md): at a fixed interior ball its normalized indicator is a scalar dual test. Multiplying by a fixed unit vector gives the component tests for the vector weak limit.
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bound the component in the direction of the vector ball average by the Euclidean length. The scalar ball average is nonnegative as a limit of averages of $g_i$, including when the vector average is zero.
- [Lebesgue differentiation theorem for doubling measures](../../../differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): take shrinking ball averages at common Lebesgue points of the scalar limit and the finitely many components of the vector limit.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.3, Theorem 2.26 and proof, pp. 46–47](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=49); [coordinate product norm, p. 36](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=39).

## Related topics

- [Weak $L^p$ limits of nonnegative functions are nonnegative](../weak-limits-of-nonnegative-functions/ae-nonneg-of-weak-tendsto-of-ae-nonneg.md)
