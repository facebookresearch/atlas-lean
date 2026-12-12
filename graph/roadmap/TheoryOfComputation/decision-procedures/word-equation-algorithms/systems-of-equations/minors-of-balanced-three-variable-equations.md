# Minors of balanced three-variable equations share one factor

For two balanced equations in three unknowns, the three minors of their polynomial encodings are one polynomial times $(X_1-1,X_2-1,X_3-1)$.

Let $E_1,E_2$ be balanced equations in the unknowns $\{x_1,x_2,x_3\}$. For $1 \le k,\ell \le 3$, put

$$
t_{k\ell}=S_{E_1,x_k}S_{E_2,x_\ell}-S_{E_2,x_k}S_{E_1,x_\ell}.
$$

Then there is a polynomial $t \in \mathbb{Z}[X_1,X_2,X_3]$ such that

$$
(t_{23},t_{31},t_{12})=t(X_1-1,X_2-1,X_3-1).
$$

In particular, if one of the three minors is nonzero, then all three are nonzero.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)
- [Polynomial encoding of word equations](polynomial-encoding-of-word-equations.md)

## Proof depends on

None.

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Lemma 22 and Corollary 23
