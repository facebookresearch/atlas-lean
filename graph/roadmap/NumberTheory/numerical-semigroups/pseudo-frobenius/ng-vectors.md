# NG-vectors of a numerical semigroup

Let $S$ be a numerical semigroup with minimal generators $n_1<\dots<n_e$, $e\ge2$; so no $n_h$ is a sum of two nonzero elements of $S$. Let $F$ be the greatest integer not in $S$, and let $\operatorname{PF}(S)$ be the set of the integers $f\notin S$ with $f+s\in S$ for every nonzero $s\in S$. An *NG-vector* of $S$ is a tuple $(f_1,\dots,f_e)$ of elements of $\operatorname{PF}(S)$ with

$$
n_h+f_h-f\in S\qquad\text{for all }1\le h\le e\text{ and all }f\in\operatorname{PF}(S).
$$

1. The elements of $\operatorname{PF}(S)$ are positive, and $F$ is the greatest of them. The difference of two different elements of $\operatorname{PF}(S)$ is not in $S$.
2. Every NG-vector has $f_1=F$.
3. Let $(f_1,\dots,f_e)$ be an NG-vector with $f_h\ne F$ for some $h$, and let $i$ be the least index with $f_i\ne F$. Then $f_i=F-n_i+n_\ell$ for some $\ell<i$.
4. The tuple $(F,\dots,F)$ is an NG-vector if and only if $S$ is [almost symmetric](almost-symmetric.md), that is, for every $x\in\mathbb N\setminus S$ either $F-x\in S$ or $x\in\operatorname{PF}(S)$.

## Depends on

- [Is Numerical Semigroup](../basic/is-numerical-semigroup.md)
- [Frobenius](../basic/frobenius.md), for $F$
- [Is Pseudo Frobenius](is-pseudo-frobenius.md)
- [Almost Symmetric](almost-symmetric.md)

## Proof depends on

- [Is Pseudo Frobenius](is-pseudo-frobenius.md); the proof uses only the definitions

## Expansion

Compare the definition and the items with Definition 1.2 and Proposition 1.3 of the cited article.

## Sources

- Alessio Moscariello and Francesco Strazzanti, *Nearly Gorenstein vs almost Gorenstein affine monomial curves*, *Mediterranean Journal of Mathematics* **18** (2021), no. 4, Article 127, <https://doi.org/10.1007/s00009-021-01761-1>; in arXiv:2003.05391v1, Definition 1.2 and Proposition 1.3, p. 3.
- The proof is derived here.
