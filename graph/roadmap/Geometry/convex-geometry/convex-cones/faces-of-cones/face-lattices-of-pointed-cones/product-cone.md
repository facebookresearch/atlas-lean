# Faces of a product cone

Let $R$ be a linearly ordered division ring with $0\le 1$, in which translation and multiplication on either side by a nonnegative element preserve order.

Take left $R$-modules $M$ and $N$ whose additive groups are abelian, with pointed cones $C\subseteq M$ and $D\subseteq N$. Each cone contains $0$ and is closed under addition and nonnegative scalar multiplication. Write $\mathcal F(C)$ for the faces of $C$, ordered by inclusion, and likewise for the other cones.

There is an order isomorphism

$$
\mathcal F(C\times D)\ \cong\ \mathcal F(C)\times\mathcal F(D),
$$

where the order on pairs is componentwise inclusion. It sends a face of $C\times D$ to its two coordinate projections. Its inverse sends a pair of faces $(F,G)$ to $F\times G$.

Source: Mathlib, [`PointedCone.Face.prodOrderIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Face/Lattice.lean#L180 "PointedCone.Face.prodOrderIso").
