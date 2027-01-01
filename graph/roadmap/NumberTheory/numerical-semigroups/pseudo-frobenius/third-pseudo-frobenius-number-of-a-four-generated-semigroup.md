# The pseudo-Frobenius numbers of a four-generated semigroup with an NG-vector that is not constant

Let $S$ be a numerical semigroup with exactly four minimal generators $n_1<n_2<n_3<n_4$ and with an [NG-vector](ng-vectors.md) $(f_1,f_2,f_3,f_4)$ whose entries are not all equal to $F$. Let $i$ be the least index with $f_i\ne F$, let $\ell<i$ with $f_i=F-n_i+n_\ell$, and let $j,k$ be the two other indices. Then $\operatorname{PF}(S)$ has at most three elements. If it has a third element $f$ besides $F$ and $f_i$, then

$$
f=\lambda n_k-n_j\qquad\text{or}\qquad f=\lambda n_j-n_k
$$

for an integer $\lambda\ge1$.

More precisely, for $f\in\operatorname{PF}(S)\setminus\{F,f_i\}$ the number $x=F-f+n_\ell=f_i-f+n_i$ is a nonzero element of $S$ of which every factorization uses only $n_j$ and $n_k$. If some factorization uses $n_j$, then $f+n_j$ is a positive multiple of $n_k$, and if some factorization uses $n_k$, then $f+n_k$ is a positive multiple of $n_j$.

## Depends on

- [NG-vectors of a numerical semigroup](ng-vectors.md)

## Proof depends on

- [NG-vectors of a numerical semigroup](ng-vectors.md), items 1 to 3

## Expansion

Compare the statement with the second part of Theorem 2.4 of the cited article, whose proof uses matrices of factorizations and Lemma 2.3 there.

## Sources

- Alessio Moscariello and Francesco Strazzanti, *Nearly Gorenstein vs almost Gorenstein affine monomial curves*, *Mediterranean Journal of Mathematics* **18** (2021), no. 4, Article 127, <https://doi.org/10.1007/s00009-021-01761-1>; in arXiv:2003.05391v1, Theorem 2.4 and its proof, p. 5.
- The proof is derived here.
