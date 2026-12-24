# Forward and reversed walk maxima have the same law

Let $X_1,X_2,\ldots$ be independent identically distributed real random variables. Write $S_0=0$, $S_k=\sum_{i=1}^k X_i$ for integers $k\ge 1$, and $M_n=\max_{0\le k\le n}S_k$. Fix an integer $n\ge 0$. The partial sum of the first $j$ increments in reverse order is $R_{n,j}=S_n-S_{n-j}$ for $j=0,\ldots,n$, including $R_{n,0}=0$. Then for every $x\in\mathbb R$,

$$
\mathbb P\!\left(\max_{0\le j\le n}R_{n,j}\le x\right)=\mathbb P(M_n\le x).
$$

This is equality of the two maximum laws at the fixed horizon $n$, not equality of their values on each sample path. At $n=0$ both maxima are zero.

## Depends on

- [Running and all-time maxima of a walk](running-and-all-time-walk-maxima.md)

## Proof depends on

None.

## Sources

- Onno Boxma, Offer Kella and Michel Mandjes, "On fluctuation-theoretic decompositions via Lindley-type recursions", [arXiv:2212.01811](https://arxiv.org/abs/2212.01811), §5, reversed sums in the first coordinate of (58)–(59) and equality in law in (60); §4, the scalar equality in law in (46).
