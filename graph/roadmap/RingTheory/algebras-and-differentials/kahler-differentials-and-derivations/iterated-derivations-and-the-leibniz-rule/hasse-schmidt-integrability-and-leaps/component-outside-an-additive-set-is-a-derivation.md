# A component outside an additively closed set of indices is a derivation

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $D$ a [Hasse–Schmidt derivation](higher-derivations.md) of $A$ over $k$ of length $m$, a positive integer or $\infty$. Let $X$ be a set of positive integers such that $u+v\in X$ for all $u,v\in X$; the empty set is allowed. Let $i\le m$ be a positive integer with $i\notin X$, and suppose that $D_u=0$ for every positive integer $u<i$ with $u\notin X$. Then $D_i$ is a $k$-derivation of $A$:

$$D_i(ab)=aD_i(b)+D_i(a)b\qquad(a,b\in A).$$

With $X$ empty this says that the first nonzero positive component of $D$ is a derivation. With $X$ the set of the positive multiples of an integer $e\ge1$ it applies to the first nonzero component at an index not divisible by $e$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)

## Proof depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the product identity at index $i$

## Expansion

First compare the case of the multiples of $e$ with the cited lemma. The proof given with this page uses only the product identity.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, Lemma 1.10, pp. 3–4, for the case that $X$ is the set of the positive multiples of an integer $e$. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
- The statement for a general additively closed set $X$ is derived here.
