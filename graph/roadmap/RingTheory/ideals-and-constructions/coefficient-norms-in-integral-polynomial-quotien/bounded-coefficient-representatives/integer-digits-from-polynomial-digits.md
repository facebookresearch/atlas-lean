# Integer digits from polynomial digits

Fix $\alpha\in\mathbb C$, nonnegative integers $d,M$, and a finite set $D\subseteq\mathbb Z[\alpha]$. Suppose each $a\in D$ has a chosen representation $a=\sum_{i=0}^d b_{a,i}\alpha^i$ with integers $|b_{a,i}|\le M$.

For every $n\ge 0$ and $a_0,\ldots,a_n\in D$ there are integers $c_0,\ldots,c_{n+d}$ satisfying

$$
\sum_{j=0}^n a_j\alpha^j=\sum_{k=0}^{n+d}c_k\alpha^k,\qquad |c_k|\le(d+1)M.
$$

In particular, if finite sums with digits in $D$ represent all of $\mathbb Z[\alpha]$, the integers from $-(d+1)M$ to $(d+1)M$ form an alphabet representing exactly that ring.

## Depends on

- [Polynomials in one variable](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial evaluation](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)

## Expansion

Check the change of alphabets in the cited lemma. Distinguish the uniform coefficient bound from the length bound, which depends on the input.

## Sources

Shigeki Akiyama, Jörg M. Thuswaldner and Toufik Zaïmi, *Characterisation of the numbers which satisfy the height reducing property*, Indagationes Mathematicae 26 (2015), 24–27, DOI 10.1016/j.indag.2014.03.003, arXiv:1402.1586v2, p. 4, Lemma 3, for the change of alphabet. The result is derived here.
