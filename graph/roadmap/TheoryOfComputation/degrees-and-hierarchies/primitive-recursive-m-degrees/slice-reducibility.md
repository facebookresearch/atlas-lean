# Comparing two primitive recursive slices of a sparse set

Suppose $A\subseteq\mathbb N$ is super pr-sparse and $X,Y\subseteq\mathbb N$ are primitive recursive. Then $A\cap X\leq_m^{\mathrm{pr}} A\cap Y$ if and only if one of these alternatives holds:

- $A\cap Y\ne\varnothing$ and $A\cap(X\setminus Y)$ is primitive recursive;
- $A\cap Y=A\cap X=\varnothing$.

The alternatives distinguish the empty target from a nonempty primitive recursive target.

## Depends on

- [Super pr-sparse sets](super-pr-sparseness.md)
- [Primitive recursive many-one reducibility](many-one-reducibility.md)

## Proof depends on

- [Splitting a set along a primitive recursive cut](splitting-a-set.md)
- [Common lower bounds of opposite sparse slices](common-lower-bounds.md)

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Lemma 3.5(iii), including its empty-target case.
