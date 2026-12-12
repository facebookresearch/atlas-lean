# Existence of a super pr-sparse set

There exist a computable set $A\subseteq\mathbb N$ and a strictly increasing computable function $f:\mathbb N\to\mathbb N$ such that $A$ is super pr-sparse via $f$.

## Proof sketch

List the unary primitive recursive functions as $p_0,p_1,\ldots$. At stage $s+1$ the authors set $\chi_A(f(s))$ to $1$ if $p_s(f(s))=0$, and to $0$ otherwise. Thus $\chi_A$ differs from every function on the list. While computing the stage they rule out successive positions above $f(s)$; they choose $f(s+1)$ beyond the earlier values $p_j(f(s))$ for $j\leq s$ and at least as large as the computation time. These are the gap and time bounds in the definition.

## Depends on

- [Super pr-sparse sets](super-pr-sparseness.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Lemma 3.3 and equation (2).
