# Sums of squares of orthogonal subspaces add

Let $N \in \mathbb{N}$ and give $\mathbb R^N$ the [inner product](../../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md) $\langle s, t\rangle = \sum_{k=1}^N s_kt_k$, with norm $\|t\| = \langle t, t\rangle^{1/2}$. A subspace $U$ of $\mathbb R^N$ is finite-dimensional and so [complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md); write $P_U$ for its [orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md), the map sending $y$ to the vector $P_Uy \in U$ with $y - P_Uy$ orthogonal to every vector of $U$. Let $U_1$ and $U_2$ be orthogonal [subspaces](../../../../Algebra/modules/submodule.md) of $\mathbb R^N$, that is, $\langle u_1, u_2\rangle = 0$ for all $u_1 \in U_1$ and $u_2 \in U_2$, and let $U_1 + U_2 = \{u_1 + u_2 : u_1 \in U_1,\ u_2 \in U_2\}$. Then for every $y \in \mathbb R^N$

$$\|P_{U_1 + U_2}\,y\|^2 = \|P_{U_1}y\|^2 + \|P_{U_2}y\|^2 .$$

## Remarks

The source's claims beyond the statement above. Oehlert considers a pair of models $M_1$, $M_2$ and their sum $M_{12} = M_1 \dot{+} M_2$, which the book calls their union (App. A.4, p. 571), and concludes that the sums of squares of $M_1$ and $M_2$ add up to that of $M_{12}$ exactly when the two models are orthogonal (App. A.4, p. 572).


Oehlert states this for $N \ge 1$; the statement for all $N \in \mathbb{N}$ is proved here.

## Depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Finite-dimensional subspaces are complete](../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)

## Proof depends on

- [Submodule](../../../../Algebra/modules/submodule.md) and [Modular lattice](../../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md): the lattice of subspaces of $\mathbb R^N$ is modular, so $(U_2 + U_1) \cap U_1^\perp \subseteq U_2 + (U_1 \cap U_1^\perp)$, since $U_2 \subseteq U_1^\perp$, and the reverse inclusion holds because $U_2$ and $U_1 \cap U_1^\perp$ lie in both $U_1 + U_2$ and $U_1^\perp$.
- [Inner product on a finite ℓ² product of inner product spaces](../../../../Analysis/hilbert-spaces/hilbert-direct-sum-finite.md): $\langle x, x\rangle = \|x\|^2$ vanishes only at $x = 0$, so $U_1 \cap U_1^\perp = \{0\}$ and $(U_1 + U_2) \cap U_1^\perp = U_2$.
- [The increment of nested projections is a projection](../analysis-of-variance/increment-projection-eq.md): with the subspaces $U_1 \le U_1 + U_2$ in the roles of $P_0 \le P_1$, it gives $P_{U_2}y = P_{U_1 + U_2}y - P_{U_1}y$.
- [Sum-of-squares split for nested projections](../analysis-of-variance/sum-sq-split-nested.md): for the same pair, $\|P_{U_1 + U_2}y\|^2 = \|P_{U_1}y\|^2 + \|P_{U_1 + U_2}y - P_{U_1}y\|^2$.

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=591), W. H. Freeman, 2000, App. A.4, pp. 571–572 (the squared norm of the projection of $y$ onto a model subspace is that subspace's sum of squares, App. A.2, pp. 566–567); read in the author's 2010 PDF, whose page numbers are used.
