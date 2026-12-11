# Veblen–Young projective space

A Veblen–Young projective space is a point-line incidence structure in which any two distinct points lie on a unique line, every line contains at least three points, and any line meeting two sides of a triangle not at a vertex meets the third side.

Let $\mathcal{P}$ be a type of points and $\mathcal{L}$ a collection of subsets of $\mathcal{P}$ called lines. The pair $(\mathcal{P}, \mathcal{L})$ is a **Veblen–Young projective space** if:

1. For all distinct $A, B \in \mathcal{P}$, there exists a unique line $AB \in \mathcal{L}$ containing both $A$ and $B$.
2. (**Veblen–Young / Pasch axiom.**) If $A, B, C, D \in \mathcal{P}$ are four pairwise distinct points such that lines $AB$ and $CD$ intersect in a point, then lines $AC$ and $BD$ also intersect in a point.
3. Every line $\ell \in \mathcal{L}$ contains at least three distinct points.

A subset $S \subseteq \mathcal{P}$ is a **projective subspace** if for all distinct $P, Q \in S$ the line $PQ$ is contained in $S$. The projective span of a subset is the intersection of all projective subspaces containing it. A subset $B \subseteq S$ generates $S$ when its projective span is $S$, and is a minimal generating subset when no proper subset of $B$ generates $S$.

For a projective subspace $S$ of a Veblen–Young projective space, the **projective dimension** $\dim(S)$ is one less than the cardinality of a minimal generating subset of $S$ (with $\dim(\varnothing) = -1$ and $\dim(\{P\}) = 0$). More precisely, dimensions take values in cardinals with an additional bottom element representing $-1$: zero cardinality gives bottom, a nonzero finite cardinal $n$ gives $n-1$, and an infinite cardinal $\kappa$ gives $\kappa$. For every such dimension value $d$, $\dim(S)=d$ if and only if some minimal generating subset of $S$ has cardinality giving $d$ by this convention. No finiteness assumption is imposed.

## Sources

- O. Veblen and J. W. Young, [*Projective Geometry*, Vol. 1](https://archive.org/details/projectivegeomet01vebluoft), Ginn and Company, 1910, Ch. I, §§1–4, pp. 16–24.
- F. Buekenhout and A. M. Cohen, [*Diagram Geometry*](https://doi.org/10.1007/978-3-642-34453-4), Springer, 2013, Ch. 2, §2.1.
