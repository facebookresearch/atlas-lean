# Pseudoinverse

Let $V$ and $W$ be inner product spaces over $\mathbb F = \mathbb R$ or $\mathbb C$, with $V$ finite-dimensional, and
let $T \colon V \to W$ be a linear map. The pseudoinverse of $T$ is the linear map $T^\dagger \colon W \to V$ that sends
$w \in W$ to the unique vector of $(\operatorname{null} T)^\perp$ that $T$ maps to the orthogonal projection of $w$ onto
$\operatorname{range} T$.

## Idea

There are two choices behind a least-squares solution. If $w$ lies outside the range of $T$, first choose the attainable output closest to $w$. Even for that output there may be many inputs: adding a vector in $\ker T$ does not change the output. The pseudoinverse picks the input of smallest norm. For an invertible map neither choice is needed, and the pseudoinverse agrees with the ordinary inverse.

When $W$ is also finite-dimensional, a singular value decomposition gives the same construction: exchange the input and output singular vectors and replace each **positive** singular value by its reciprocal.

## Statements

- [Pseudoinverse of a linear map](moore-penrose-pseudoinverse.md)
- [Pseudoinverse on the range](eq-pseudoinverse-of-mem-range-iff.md)
- [Pseudoinverse on the orthogonal complement of the range](pseudoinverse-apply-eq-zero-of-mem-ortho.md)
- [Pseudoinverse of an isomorphism](pseudoinverse-linear-equiv.md)
- [Projection onto the range](comp-pseudoinverse.md)
- [Projection perpendicular to the kernel](pseudoinverse-comp.md)
- [Least-squares residual and all minimizers](pseudoinverse-least-squares.md)
- [Least norm among least-squares solutions](pseudoinverse-min-norm.md)
- [Matrix of the pseudoinverse](to-matrix-pseudoinverse.md)

## Sources

- S. Axler, [*Linear Algebra Done Right*, 4th ed.](https://linear.axler.net/LADR4e.pdf), Springer, 2024, 6.67–6.70, pp. 220–222 (restriction, definition, projections and least squares), and 7.75, equation 7.78, p. 275 (singular values).
