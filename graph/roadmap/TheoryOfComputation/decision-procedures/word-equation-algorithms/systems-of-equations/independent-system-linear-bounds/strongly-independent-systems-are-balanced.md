# Strongly independent systems with a rank-n-minus-one solution are balanced

Every equation in a strongly independent system with at least two equations and a common linear-rank-$(n-1)$ solution is balanced.

Let $T$ be strongly independent in $n$ unknowns, let $|T|\ge2$, and suppose $T$ has a common solution $h$ of rank $n-1$. Then every $E=(u,v)\in T$ satisfies $|u|_x=|v|_x$ for every unknown $x$.

If some $E_i=(u_i,v_i)$ were unbalanced, the nonzero vector

$$
\delta=(|u_i|_{x_1}-|v_i|_{x_1},\dots,|u_i|_{x_n}-|v_i|_{x_n})
$$

would be normal to $\Gamma_g$ for every solution $g$ of $E_i$. Hence every rank-$(n-1)$ solution of $E_i$ has $\Gamma_g=\delta^\perp$. A strong-independence witness $h'$ for deleting another equation $E_j$ solves $E_i$ but not $E_j$ and has rank $n-1$, so $\Gamma_{h'}=\delta^\perp=\Gamma_h$. This contradicts the linear nonequivalence of a common solution and a solution distinguishing $E_i$ from $E_j$.

## Depends on

- [Independent systems of constant-free word equations](../independent-systems-of-word-equations.md)
- [Linear rank of a word morphism](linear-rank-of-word-morphisms.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)

## Proof depends on

- [Distinguishing rank-n-minus-one solutions are linearly nonequivalent](distinguishing-solutions-are-linearly-nonequivalent.md)
- [Polynomial solution identity for a word equation](word-equation-polynomial-solution-identity.md)
- [Rank-n-minus-one solutions divide polynomial minors](rank-n-minus-one-solutions-divide-polynomial-minors.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, discussion after Theorem 21, with Lemmas 12 and 20
