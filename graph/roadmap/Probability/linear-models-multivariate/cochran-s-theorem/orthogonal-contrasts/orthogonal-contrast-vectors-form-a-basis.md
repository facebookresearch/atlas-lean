# Vectors of a complete set of orthogonal contrasts form an orthogonal basis

Consider a one-way layout with $g \ge 1$ groups, in which group $i$ has $n_i \ge 1$ responses, $N = n_1 + \dots + n_g$, and $\mathbb R^N$, indexed by the pairs $(i, j)$ with $1 \le j \le n_i$, carries the [inner product](../../../../Analysis/hilbert-spaces/orthonormal-bases/hilbert-direct-sum-finite.md) $\langle s, t\rangle = \sum_{i,j}s_{ij}t_{ij}$. Let $M \subseteq \mathbb R^N$ be the [subspace](../../../../Algebra/modules/submodule.md) of the vectors that are constant within each group, $\mathbf 1$ the vector whose entries are all $1$, and, for a [contrast](contrast.md) $w = (w_1, \dots, w_g)$, $t(w) \in \mathbb R^N$ the vector with entries $t(w)_{ij} = w_i/n_i$. Then the subspace

$$M \cap \mathbf 1^\perp = \{t \in M : \langle t, \mathbf 1\rangle = 0\}$$

of $M$, the [orthogonal complement](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-complement.md) of $\mathbf 1$ in $M$, has [dimension](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md) $g - 1$. If $w^{(1)}, \dots, w^{(g-1)}$ are [mutually orthogonal](orthogonal-contrasts.md) contrasts, then $t(w^{(1)}), \dots, t(w^{(g-1)})$ is a [basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md) of $M \cap \mathbf 1^\perp$ whose vectors are pairwise orthogonal. The page assumes that each $w^{(k)}$ is nonzero. For $g = 1$ the subspace is $\{0\}$ and the family is empty.

## Depends on

- [Contrast in group means](contrast.md)
- [Orthogonal contrasts](orthogonal-contrasts.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../../Analysis/hilbert-spaces/orthonormal-bases/hilbert-direct-sum-finite.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-complement.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Nonzero pairwise orthogonal vectors in a real or complex inner product space are linearly independent](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/orthogonal-set-nonzero-linearly-independent.md): the $g$ indicator vectors of the groups, which span $M$, are nonzero and pairwise orthogonal, so they form a basis of $M$ and $\dim M = g$; the same holds for the vectors $t(w^{(k)})$.
- [Dimension of the orthogonal complement in a finite-dimensional real or complex inner product space](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/orthogonal-projections/orthogonal-complement-dimension.md): in $M$, which contains $\mathbf 1 \ne 0$, the complement of the line of $\mathbf 1$ has dimension $g - 1$.
- [Vector of a contrast in the space of observations](contrast-vector-in-observation-space.md): each $t(w^{(k)})$ is a nonzero vector of $M \cap \mathbf 1^\perp$, and $t(w^{(k)})$ and $t(w^{(l)})$ are orthogonal for $k \ne l$.
- [A linearly independent family of as many vectors as the dimension spans the space](../../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md): $g - 1$ linearly independent vectors in the $(g-1)$-dimensional space $M \cap \mathbf 1^\perp$ span it.

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=598), W. H. Freeman, 2000, App. A.7, p. 578; read in the author's 2010 PDF, whose page numbers are used.
