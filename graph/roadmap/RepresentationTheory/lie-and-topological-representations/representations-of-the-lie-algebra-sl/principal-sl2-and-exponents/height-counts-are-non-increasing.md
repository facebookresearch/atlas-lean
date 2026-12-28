# The height counts of the positive roots are non-increasing

In a finite-dimensional simple complex Lie algebra, the number of positive roots of height $m+1$ is at most the number of positive roots of height $m$.

Let $\mathfrak g$ be a finite-dimensional simple complex Lie algebra with a chosen base, and for $m \ge 1$ let $r_m = \#\{\beta \in R^+ : \operatorname{ht}(\beta) = m\}$. Then $r_{m+1} \le r_m$ for every $m \ge 1$. In particular the multiplicities $r_m - r_{m+1}$ of [the exponents](lie-exponents.md) are nonnegative, and $r_m = 0$ for all large $m$.

## Depends on

- [Simple Lie algebra](../../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Exponents of a simple Lie algebra by root height](lie-exponents.md)
- [Height of a root relative to a base](root-height.md)

## Proof depends on

- [Root heights in the principal sl₂ grading](principal-grading.md)
- [The principal sl₂-subalgebra from simple root vectors](principal-triple.md)

## Expansion

A good expansion first checks the statement against the reference, at the places given under Sources. The prerequisites above are those of a proof through the principal $\mathfrak{sl}_2$, for which it then states:

- on a finite-dimensional $\mathfrak{sl}_2(\mathbb C)$-module the lowering operator is injective on each weight space of positive weight;
- for the principal triple $(E,H,F)$, $\operatorname{ad}F$ maps the $(2m+2)$-eigenspace of $\operatorname{ad}H$ into the $2m$-eigenspace, and these have the dimensions $r_{m+1}$ and $r_m$.

## Sources

- T. Abe, M. Barakat, M. Cuntz, T. Hoge and H. Terao, [*The freeness of ideal subarrangements of Weyl arrangements*](https://doi.org/10.4171/JEMS/615), *Journal of the European Mathematical Society* 18 (2016), no. 6, 1339–1348, for the inequality for every ideal of positive roots, the set of all positive roots included: §1, footnote 1, p. 1339, with §3, Theorem 3.1, p. 1342, and the proof of Theorem 1.1, §5, p. 1347 (not read; unverified).
