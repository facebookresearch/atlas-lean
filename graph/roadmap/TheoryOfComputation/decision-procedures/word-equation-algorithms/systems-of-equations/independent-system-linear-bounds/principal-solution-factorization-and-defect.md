# Principal-solution factorization and the defect effect

Every solution factors essentially uniquely through a principal solution, whose rank is its alphabet size and is lowered by a nontrivial equation.

Let $h$ solve a system $T$. There are, uniquely up to renaming letters, a principal solution $g$ of $T$ and a nonerasing morphism $\vartheta$ such that $h=\vartheta\circ g$. Take the target alphabet of $g$ to be precisely $\operatorname{alp}(g)$, with $\vartheta$ defined on that alphabet. The count vectors in $G_g$ indexed by these occurring letters are linearly independent, so

$$
\operatorname{rank}(g)=|\operatorname{alp}(g)|,
$$

and $\operatorname{rank}(h)\le\operatorname{rank}(g)$. If $T$ is nontrivial in $n$ unknowns, then $|\operatorname{alp}(g)|<n$.

Consequently, for a nontrivial system in three unknowns, the principal divisor of a nonperiodic solution has rank $2$: it is nonperiodic, hence has at least two letters, while the defect effect gives at most two.

## Depends on

- [Linear rank of a word morphism](linear-rank-of-word-morphisms.md)
- [Principal solutions of word equations](principal-solutions-of-word-equations.md)

## Proof depends on

None.

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Section 2, Theorem 1, Lemma 2 and Remark 1; Section 4, discussion before Corollary 23
