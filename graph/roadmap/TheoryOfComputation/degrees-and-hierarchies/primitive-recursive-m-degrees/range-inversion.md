# Primitive recursive range test and inversion on an increasing range

Let $f:\mathbb N\to\mathbb N$ be strictly increasing and total computable, and suppose that the relation $f(x)=y$ is primitive recursive in $(x,y)$. A primitive recursive procedure decides whether a given $y$ is in the range of $f$ and, when it is, returns the unique $x$ with $f(x)=y$.

## Proof sketch

It suffices to search $x\leq y$: strict increase gives $f(y+1)\geq y+1$. The search uses only the primitive recursive graph test.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Lemma 1.2 and its proof.
