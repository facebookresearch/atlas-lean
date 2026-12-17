# Common rank-n-minus-one solutions of strongly independent equations are bounded

Two strongly independent equations have only linearly many pairwise linearly nonequivalent common solutions of linear rank $n-1$.

Let $E=(u,v)$ and $E'=(u',v')$ be strongly independent equations in $n$ unknowns, let $m$ be the number of their pairwise linearly nonequivalent common rank-$(n-1)$ solutions, and write $|E|=|uv|$ and $|E|_x=|uv|_x$. Then

1. $m\le|E|+|E'|$;
2. for every $k<\ell$ such that

    $$
    t_{k\ell}=S_{E,x_k}S_{E',x_\ell}-S_{E',x_k}S_{E,x_\ell}\ne0,
    $$

    one has $m\le2(|E|_{x_k}+|E|_{x_\ell})$.

At least one such pair $k<\ell$ exists.

Every common rank-$(n-1)$ class supplies a distinct irreducible binomial factor for the degree bound in item 1, including a possible erasing class. For item 2, at most one class is erasing, so the remaining $m-1$ factors force at least $m$ minimal monomials, while the selected minor has at most $2(|E|_{x_k}+|E|_{x_\ell})$ minimal monomials.

## Depends on

- [Linear rank of a word morphism](linear-rank-of-word-morphisms.md)
- [Polynomial data of a word equation](word-equation-polynomial-data.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)

## Proof depends on

- [Hyperplane-binomial divisibility and irreducibility](hyperplane-binomial-divisibility-and-irreducibility.md)
- [Rank-n-minus-one solutions divide polynomial minors](rank-n-minus-one-solutions-divide-polynomial-minors.md)
- [Products of binomial factors have many minimal monomials](products-of-binomial-factors-have-many-minimal-monomials.md)
- [Strongly independent equations have at most one erasing class](strongly-independent-equations-have-at-most-one-erasing-class.md)
- [Strongly independent equations have a nonzero polynomial minor](strongly-independent-equations-have-a-nonzero-minor.md)
- [Polynomial minors have few minimal monomials](polynomial-minors-have-few-minimal-monomials.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Theorem 19, with Lemmas 11, 12 and 15–18 and Theorem 14
