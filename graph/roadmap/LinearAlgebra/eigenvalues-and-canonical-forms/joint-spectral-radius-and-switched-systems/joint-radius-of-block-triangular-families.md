# Joint spectral radius of a block upper triangular family

Let $(A_i)_{i\in I}$ be a finite nonempty family of real square matrices with
a common block decomposition of sizes $n_1,\ldots,n_r$, where $r\ge1$ and each
$n_j\ge1$. Suppose every block below the diagonal vanishes in every $A_i$.
Write $A_i^{(j)}$ for its $j$th diagonal block. Then

$$
\rho((A_i)_{i\in I})=\max_{1\le j\le r}\rho((A_i^{(j)})_{i\in I}).
$$

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)

## Proof depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md): use the product limit for the full family and each family of diagonal blocks.

## Expansion

Separate the estimate for the off-diagonal block of a product with two block
rows from the induction on the number of diagonal blocks. Allow diagonal
families of joint spectral radius zero.

## Sources

- C. Heuberger, D. Krenn and T. Lechner, [*Analysis of Regular Sequences: Summatory Functions and Divide-And-Conquer Recurrences*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol302-aofa2024/LIPIcs.AofA.2024.24/LIPIcs.AofA.2024.24.pdf), AofA 2024, LIPIcs 302, proof of Theorem 5, p. 24:9, diagonal-block formula.
