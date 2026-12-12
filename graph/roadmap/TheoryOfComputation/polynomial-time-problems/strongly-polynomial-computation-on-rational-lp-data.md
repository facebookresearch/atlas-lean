# Strongly polynomial computation on rational LP data

For an $m$-by-$n$ rational matrix $A$ and rational vectors $b$ and $c$ of lengths $m$ and $n$, respectively, let $L$ be the total binary encoding length of their entries. Each rational is given by an integer numerator and a positive integer denominator, so the input contains $K=2(mn+m+n)$ integers.

An algorithm on these inputs is **strongly polynomial in the Turing model** if there are fixed polynomials $P$ and $Q$ such that both bounds hold on every input:

1. Its only numerical operations are addition, subtraction, multiplication, division by a nonzero number, and comparisons ($\ge$). Their total number is at most $P(K)$, independently of the bit lengths of the coefficients.
2. The binary encoding length of every number produced during the computation is at most $Q(L)$. In the representation used by Dadush and coauthors, the bound is on the numerator–denominator pair actually stored; arithmetic does not automatically reduce it to lowest terms.

For stored pairs $(p,q)$ and $(r,s)$ with $q,s>0$, their sum and difference are stored as $(ps+rq,qs)$ and $(ps-rq,qs)$, their product as $(pr,qs)$, and their quotient (when $r\ne0$) as $(ps,qr)$ with both signs reversed if $r<0$; comparisons use the represented values $p/q$ and $r/s$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Dadush, Z. K. Koh, B. Natura, N. Olver and L. A. Végh, [*A Strongly Polynomial Algorithm for Linear Programs with At Most Two Nonzero Entries per Row or Column*](https://doi.org/10.1145/3618260.3649764), STOC 2024, §1.3, p. 1564 (both bounds, the input dimension and rational division).
- The same authors, [*Solving Classes of Linear Programs with Strongly Polynomial Straight Line Complexity in Strongly Polynomial Time*](https://arxiv.org/abs/2610.26073v1), arXiv:2610.26073v1 (2026), §1.1, pp. 3–4, especially Definition 1.2 and the arithmetic on encoded rationals following it.
