# Veblen–Young projective space

A Veblen–Young projective space is a point-line incidence structure in which any two distinct points lie on a unique line, every line contains at least three points, and any line meeting two sides of a triangle not at a vertex meets the third side.

Let $\mathcal{P}$ be a set of points and $\mathcal{L}$ a collection of subsets of $\mathcal{P}$ called lines. The pair $(\mathcal{P}, \mathcal{L})$ is a **Veblen–Young projective space** if:

1. For all distinct $A, B \in \mathcal{P}$, there exists a unique line $AB \in \mathcal{L}$ containing both $A$ and $B$.
2. (**Veblen–Young / Pasch axiom.**) If $A, B, C, D \in \mathcal{P}$ are four pairwise distinct points such that lines $AB$ and $CD$ intersect in a point, then lines $AC$ and $BD$ also intersect in a point.
3. Every line $\ell \in \mathcal{L}$ contains at least three distinct points.

A subset $S \subseteq \mathcal{P}$ is a **projective subspace** if for all distinct $P, Q \in S$ the line $PQ$ is contained in $S$. The **projective dimension** $\dim(S)$ is one less than the cardinality of a minimal generating subset of $S$ (with $\dim(\varnothing) = -1$ and $\dim(\{P\}) = 0$).

*Formalization note.* In the Lean, the projective span of a set is the intersection of all projective subspaces containing it, and a generating subset $B$ of $S$ is minimal when no proper subset of $B$ has span $S$. Dimensions take values in the cardinals with an added bottom element standing for $-1$: cardinality zero gives the bottom, a nonzero finite cardinal $n$ gives $n-1$, and an infinite cardinal $\kappa$ gives $\kappa$; $\dim(S) = d$ exactly when some minimal generating subset of $S$ has a cardinality giving $d$ in this way. No finiteness assumption is imposed, and points form a type.

## Sources

- O. Veblen and J. W. Young, [*Projective Geometry*, Vol. 1](https://archive.org/details/projectivegeomet01vebluoft), Ginn and Company, 1910, Ch. I, §§1–4, pp. 16–24.
- F. Buekenhout and A. M. Cohen, [*Diagram Geometry*](https://doi.org/10.1007/978-3-642-34453-4), Springer, 2013, Ch. 2, §2.1.
