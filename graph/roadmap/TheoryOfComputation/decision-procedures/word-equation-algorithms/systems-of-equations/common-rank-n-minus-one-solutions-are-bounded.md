# Common rank-n-minus-one solutions of strongly independent equations are bounded

Two strongly independent equations have only linearly many pairwise linearly nonequivalent common solutions of rank $n-1$.

Let $E$ and $E'$ be strongly independent equations in $n$ unknowns, and let $m$ be the number of their pairwise linearly nonequivalent common solutions of rank $n-1$. Then

1. $m \le |E| + |E'|$, and
2. there are indices $k < \ell \le n$ such that $m \le 2(|E|_{x_k} + |E|_{x_\ell})$.

Here two rank-$(n-1)$ solutions $h,h'$ are linearly equivalent when $\Gamma_h = \Gamma_{h'}$. For the polynomial encodings of $E$ and $E'$, strong independence makes some minor

$$
t_{k\ell} = S_{E,x_k}S_{E',x_\ell} - S_{E',x_k}S_{E,x_\ell}
$$

nonzero. Each nonerasing equivalence class supplies a distinct irreducible binomial factor of this minor. Degree bounds give item 1, while a bound of $2(|E|_{x_k}+|E|_{x_\ell})$ on its minimal monomials gives item 2. At most one further class can be erasing.

## Depends on

- [Rank and defect of solutions of word equations](rank-and-defect-of-word-equation-solutions.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)

## Proof depends on

- [Polynomial encoding of word equations](polynomial-encoding-of-word-equations.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Theorem 19, with Lemmas 11, 12 and 16–18
