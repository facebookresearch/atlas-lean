# Strongly independent systems with a rank-n-minus-one solution are balanced

Every equation in a strongly independent system with at least two equations and a common solution of rank $n-1$ is balanced.

Let $T$ be a strongly independent system in $n$ unknowns, let $|T| \ge 2$, and suppose that $T$ has a solution of rank $n-1$. Then every equation $E=(u,v)$ in $T$ satisfies $|u|_x=|v|_x$ for every unknown $x$.

Indeed, if $E_i$ were unbalanced, Saarela's theorem says that every rank-$(n-1)$ solution of $E_i$ would solve any equation $E_j$ for which the pair $E_i,E_j$ has a common rank-$(n-1)$ solution. This contradicts the strong-independence witness for deleting $E_j$, which solves $E_i$ but not $E_j$.

The hypothesis $|T| \ge 2$ is necessary: a one-equation independent system can be unbalanced and still have a nonperiodic solution.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)
- [Rank and defect of solutions of word equations](rank-and-defect-of-word-equation-solutions.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)

## Proof depends on

None.

## Sources

- Aleksi Saarela, "Systems of word equations, polynomials and linear algebra: A new approach", *European Journal of Combinatorics* 47 (2015), 1–14, https://doi.org/10.1016/j.ejc.2015.01.005; read as arXiv:1401.7498v1, https://arxiv.org/abs/1401.7498v1, Theorem 6.1 and the discussion immediately before Corollary 6.2
- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, discussion after Theorem 21
