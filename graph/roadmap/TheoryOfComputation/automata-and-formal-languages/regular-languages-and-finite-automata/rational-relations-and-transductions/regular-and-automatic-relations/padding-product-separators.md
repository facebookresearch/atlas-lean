# Raising the product bound in a separation problem

Fix an integer $k>2$. Given binary automatic relations $R_1,R_2$ over a finite alphabet
$\Sigma$, extend the alphabet by pairwise distinct fresh letters $a_i,b_i$ for
$1 \le i \le k-2$. View each new letter as a one-letter word.

Form $R'_1$ by adding to $R_1$ all pairs $(a_i,b_i)$. Form $R'_2$ by adding to $R_2$ the
following pairs, with $i,j$ in the same index range:

- $(a_i,w)$ and $(w,b_i)$ for every $w \in \Sigma^*$;
- $(a_i,b_j)$ for $i \ne j$;
- $(b_i,a_j)$ for all $i,j$.

The two new relations are effectively automatic. There is a $2\text{-PROD}$ separator of
$R_1$ from $R_2$ over $\Sigma$ if and only if there is a $k\text{-PROD}$ separator of
$R'_1$ from $R'_2$ over the extended alphabet.

## Depends on

- [Regular relations](regular-relations.md)
- [Separators with a bounded number of products](product-separators.md)

## Proof depends on

- [Finite languages are regular](../../finite-languages/of-finite.md)

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §5, proof of Theorem 5.6, p. 12 (the displayed definitions of the two new relations).
