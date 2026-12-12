# Effective density of an arithmetically presented Boolean algebra

Let $n\geq 1$ and let $B$ be a $\Sigma^0_n$-Boolean algebra presented on $\mathbb N$ with equality $\approx$ and strict quotient order $\prec$. It is **effectively dense** if there is a total $\Delta^0_n$-computable function $F:\mathbb N\to\mathbb N$ such that

$$
\forall x\in\mathbb N,\qquad x\not\approx 0_B\ \Longrightarrow\ 0_B\prec F(x)\prec x.
$$

The function is defined on all indices; the strict inequalities are required only for nonzero classes. For $n=2$ the function may use the halting problem as an oracle.

## Depends on

- [Arithmetical presentations of Boolean algebras](boolean-presentation.md)
- [The class Δₙ of the arithmetical hierarchy](../arithmetical-hierarchy/is-delta.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Definition 2.1 and the opening of the proof of Lemma 3.7.
