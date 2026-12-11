# Congruent point families have matching angles

Let $(P_i)_{i\in I}$ and $(Q_i)_{i\in I}$ be two families with the same index set $I$, each in an affine space with the metric induced by a real inner product on its translation space. Suppose they are congruent: $d(P_i,P_j)=d(Q_i,Q_j)$ for every $i,j\in I$, where $d$ denotes distance in the respective space. Then for every $i,j,k\in I$,

$$
\angle P_i P_j P_k=\angle Q_i Q_j Q_k.
$$

The indices need not be distinct, and different indices may name the same point. Angles are unoriented; an angle with a zero-length arm is $\pi/2$.

Source: Mathlib, [`EuclideanGeometry.angle_eq_of_congruent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Congruence.lean#L108 "EuclideanGeometry.angle_eq_of_congruent").
