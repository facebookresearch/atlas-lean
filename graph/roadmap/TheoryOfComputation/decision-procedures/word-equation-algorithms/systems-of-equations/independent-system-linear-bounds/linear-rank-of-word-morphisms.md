# Linear rank of a word morphism

The linear rank of a word morphism is the dimension of the space spanned by its letter-count vectors.

Let $h:\{x_1,\dots,x_n\}^*\to\{a_1,\dots,a_k\}^*$. For each output letter $a_i$, define

$$
\gamma(h)_i=(|h(x_1)|_{a_i},\dots,|h(x_n)|_{a_i})\in\mathbb{Q}^n.
$$

Write $G_h=\{\gamma(h)_1,\dots,\gamma(h)_k\}$ and let $\Gamma_h$ be its rational linear span. The linear rank of $h$ is $\dim\Gamma_h$. Two morphisms $h,h'$ are linearly equivalent when $\Gamma_h=\Gamma_{h'}$.

## Depends on

- [Independent systems of constant-free word equations](../independent-systems-of-word-equations.md)

## Proof depends on

None.

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Section 2, definitions before Lemma 2, and Section 4, definition of linear equivalence
