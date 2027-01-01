# A finite test for a rational lower bound on the F-pure threshold

Let $k$ be an algebraically closed field of prime characteristic $p$, let $d\ge n\ge 1$ be
integers and put $R=k[x_1,\ldots,x_n]$. For $e\ge 1$ write
$I_e=(x_1^{p^e},\ldots,x_n^{p^e})$.

For a nonzero form $f\in R$ of degree $d$ let

$$
\tau(f)=\sup\{m/p^e:e\ge 1,\ m\ge 0,\ f^m\notin I_e\},
$$

where $e,m$ are integers. Let $0<t\le 1$ be rational and use the base-$p$ expansion of $t$
that is not eventually zero. Suppose its digits repeat with period $h\ge 1$ after the first
$b\ge 0$ digits. Put $D=\binom{n+d}{n}$, $E=b+hD$ and $N_E=\lceil p^E t\rceil-1$. Then

$$
\tau(f)\ge t\quad\Longleftrightarrow\quad f^{N_E}\notin I_E.
$$

The period need not be minimal. In particular a terminating expansion is replaced by the
one with a tail of digits $p-1$.

## Depends on

- [Characteristic of a field](../../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Multivariate polynomials and their coefficients](../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md)
- [Frobenius powers](../bracket-power.md) and [their generators](../generators-and-iteration.md)
- Eventual periodicity of rational expansions in an integer base.

## Proof depends on

- [Frobenius powers of finite sums](../../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)
- Unique $p$th roots of elements of an algebraically closed field of characteristic $p$.
- A descending sequence of subspaces of a $D$-dimensional vector space has at most $D$ strict drops.

## Expansion

Check the order of the digit operations, starting with the least significant digit, and
why equality at one step of the repeated block forces equality from then on. Compare the
threshold convention with Definition 2.1.

## Sources

The finite test and its dimension bound are derived here. For the threshold definition see
Karen E. Smith and Adela Vraciu, *Values of the F-pure threshold for homogeneous polynomials*,
arXiv:2207.11800v1, Definition 2.1, p. 3.
