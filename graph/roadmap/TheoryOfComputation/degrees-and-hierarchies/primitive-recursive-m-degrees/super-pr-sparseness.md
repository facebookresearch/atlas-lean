# Super pr-sparse sets

Let $A\subseteq\mathbb N$ be computable and let $f:\mathbb N\to\mathbb N$ be strictly increasing and computable. The set $A$ is **super pr-sparse via $f$** if all four conditions hold:

1. Its characteristic function $\chi_A$ is not primitive recursive.
2. The graph $\{(x,y):y=f(x)\}$ is a primitive recursive relation.
3. $A\subseteq\operatorname{range}(f)$, and $\chi_A(f(x))$ can be computed in at most $f(x+1)$ steps for every $x$.
4. For every unary primitive recursive function $p$ there is an $n_0$ such that $f(n+1)>p(f(n))$ for all $n\geq n_0$.

A set is **super pr-sparse** if there is such an $f$. It is the graph of $f$, not $f$ itself, that condition 2 requires to be primitive recursive.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Definition 3.1.
