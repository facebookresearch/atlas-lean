# Common lower bounds of opposite sparse slices

Suppose $A\subseteq\mathbb N$ is super pr-sparse via $f$, and let $X\subseteq\mathbb N$ be primitive recursive. If a set $D\subseteq\mathbb N$ is primitive recursively many-one reducible both to $A\cap X$ and to $A\cap(\mathbb N\setminus X)$, then $D$ is primitive recursive.

## Proof sketch

Let $p,q$ witness the two reductions. Reject an input if one output misses the range of $f$ or is on the wrong side of $X$. Otherwise the outputs are distinct values $f(k),f(l)$, with indices found by the range procedure. Membership in $A$ at the earlier value can be tested within the larger value's time bound, and either reduction determines membership in $D$.

## Depends on

- [Super pr-sparse sets](super-pr-sparseness.md)
- [Primitive recursive many-one reducibility](many-one-reducibility.md)

## Proof depends on

- [Primitive recursive range test and inversion on an increasing range](range-inversion.md)

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, proof of Lemma 3.5(ii), the algorithm in steps 1–3.
