# Second and third power sums of probability sequences

Let $(a_i)_{i\ge 1}$ be a sequence of nonnegative real numbers with $\sum_i a_i=1$; this includes finite lists padded by zeros. Put $u=\sum_i a_i^2$ and $v=\sum_i a_i^3$. Then $(u,v)$ lies in the convex hull $R$ of $(0,0)$ and all $(1/n,1/n^2)$ for positive integers $n$. Moreover the *closed* convex hull of all the pairs $(u,v)$ is exactly $R$. The uniform list on $n$ entries gives $(1/n,1/n^2)$; the origin is a limit, not the moment pair of a probability sequence.

## Proof sketch

For finite lists of a fixed length, minimize an arbitrary linear combination of the second and third elementary symmetric polynomials over the probability simplex. Among the minimizers choose one of largest squared norm. With the sum of two positive entries held fixed, the objective is affine in their product. If its coefficient is nonnegative, merging the entries gives no larger objective and strictly increases the squared norm. If its coefficient is negative, the objective is minimized by equalizing them. Thus all positive entries of the chosen minimizer are equal. Newton's identities give an affine change from the second and third elementary symmetric polynomials to the second and third power sums, since the first sum is $1$. The finite moment pairs therefore lie in the convex hull of the uniform ones. For a probability sequence, normalize longer and longer nonzero finite truncations by their sums and pass to the limit in the closed region $R$.

## Depends on

- [The region bounded by reciprocal parabola secants](reciprocal-parabola-region.md)

## Proof depends on

- [The region bounded by reciprocal parabola secants](reciprocal-parabola-region.md), for closedness.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)

## Sources

- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), e40, [doi:10.1017/fms.2024.19](https://doi.org/10.1017/fms.2024.19), pp. 7–9: Claims 2.10–2.12 and Definition 2.13. The closed hull formulation retains the limit point used in §1.1.1.
