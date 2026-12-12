# Rank and defect of solutions of word equations

The rank of a solution records the dimension of the space spanned by the letter-count vectors of the images of the unknowns, and a principal solution of a nontrivial system in $n$ unknowns has rank at most $n-1$.

Let $h : \{x_1, \dots, x_n\}^* \to \{a_1, \dots, a_k\}^*$ be a morphism. For each output letter $a_i$, define

$$
\gamma(h)_i = (|h(x_1)|_{a_i}, \dots, |h(x_n)|_{a_i}) \in \mathbb{Q}^n.
$$

Let $\Gamma_h$ be the rational vector space spanned by these vectors. The rank of $h$ is $\dim \Gamma_h$.

Every solution $h$ of a system $T$ factors through a principal solution $g$ of $T$, uniquely up to renaming the letters of $g$. For such a principal solution, the vectors $\gamma(g)_i$ are linearly independent, so the rank of $g$ is the number of letters occurring in its images. If $h = \vartheta \circ g$, then the rank of $h$ is at most the rank of $g$. When $T$ is nontrivial over $n$ unknowns, the defect effect gives $\operatorname{rank}(g) \le n-1$.

Consequently, for a nontrivial system over three unknowns, the principal divisor of a nonperiodic solution has rank $2$: it cannot have rank at most $1$, which would make all images powers of one word, and the defect effect excludes rank $3$.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)

## Proof depends on

- [Unique primitive root of a word](unique-primitive-root.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Section 2, Theorem 1, Lemma 2, Remark 1 and Lemma 15
