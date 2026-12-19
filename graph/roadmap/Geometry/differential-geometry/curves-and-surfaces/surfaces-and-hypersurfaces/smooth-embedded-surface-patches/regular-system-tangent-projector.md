# Tangent projection for a surface given by one regular equation

**Lemma (Robbin and Salamon, §2.2.1, Example 2.11, p. 89).** Let $M\subseteq\mathbb R^3$ be a two-dimensional smooth embedded submanifold without boundary, let $U\subseteq\mathbb R^3$ be open, and let $f:U\to\mathbb R$ be smooth with $0$ a regular value and $M\cap U=f^{-1}(0)$. Fix $p\in M\cap U$ and write $T_pM\subseteq\mathbb R^3$ for the tangent space to $M$ at $p$. Let $B$ be the $1\times 3$ Jacobian matrix of the derivative $Df(p):\mathbb R^3\to\mathbb R$ in the standard bases, and write $B^T$ for its transpose. Since $0$ is a regular value, $Df(p)$ is surjective, so $B$ is nonzero and $BB^T$ is an invertible $1\times 1$ matrix.

Then $T_pM=\ker B$. Let $P_p:\mathbb R^3\to\mathbb R^3$ be the orthogonal projection onto $T_pM$ for the standard Euclidean inner product, and let $I_3$ be the $3\times 3$ identity matrix. The matrix of $P_p$ in the standard basis is

$$
I_3-B^T(BB^T)^{-1}B.
$$

## Depends on

- [Recognising a sheet in a subset of space](recognising-a-sheet.md)

## Sources

- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§2.2.1, Example 2.11, p. 89](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=96).
