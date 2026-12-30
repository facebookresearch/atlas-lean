# Laurent positivity along two mutation directions

Let $\mathcal A$ be a cluster algebra of geometric type with skew-symmetric exchange matrices ($B^{\mathsf T}=-B$), tropical coefficient semifield $\mathbb P$ and $S=\mathbb Z_{\ge0}[\mathbb P]$. Write $\mathbf x_t=(x_{1;t},\ldots,x_{N;t})$ for the cluster at vertex $t$ in the tree of labeled seeds. Suppose $N\ge2$ and a nonempty mutation path from $t'$ to $t$ alternates between directions $1$ and $2$, ending in direction $1$. Use the orientation of §3.3: in the exchange matrix at $t$, $b_{12}\ge0$ (arrows from $1$ to $2$, or no arrows between them).

For any nonnegative integers $p,q$,

$$
x_{1;t'}^p x_{2;t'}^q\in S[x_{1;t}^{\pm1},\ldots,x_{N;t}^{\pm1}].
$$

The right side allows finite sums with coefficients in $S$ and integer powers of the indicated variables. Only the mutation directions are restricted to two labels, not the rank of $\mathcal A$.

## Depends on

- [Coefficient semifields and geometric type](coefficient-semifields.md)
- [Patterns and the coefficient subalgebra of cluster variables](patterns-and-the-coefficient-subalgebra-of-cluster-variables.md)
- [Laurent polynomials in the initial cluster](../laurent-subalgebra.md), for the Laurent monomials, here with coefficients in the semiring $S$.

## Proof depends on

- [Matrix mutation](../matrix-mutation.md)

## Expansion

Separate short paths and the case without arrows. For the expansion formula develop the compatible pairs of Definition 3.12, track the alternating path and the endpoint orientation, and account for the exponent shifts in common directions. Only nonnegativity is needed, not a count of terms with fixed exponents.

## Sources

- Kyungyong Lee and Ralf Schiffler, [*Positivity for cluster algebras*](https://arxiv.org/pdf/1306.2415v3), arXiv:1306.2415v3 (11 October 2014), §2, p. 5, for the quiver convention; §3.3, pp. 11–12, for the hypotheses and the nonnegativity part of Theorem 3.15; proof of Theorem 4.2, pp. 15–16, for its use on individual variables.
- The [arXiv record](https://arxiv.org/abs/1306.2415) identifies v3 as the final version accepted for *Annals of Mathematics* (listing read 19 December 2026). Journal edition: [*Ann. of Math.* (2) **182** (2015), no. 1, 73–125](https://doi.org/10.4007/annals.2015.182.1.2) (not read; unverified).
