# Translating all three points preserves the angle

Let $P$ be an affine space modelled on a real inner product space, with distance given by the norm of the displacement vector. For points $A,B,C\in P$, write $\angle ABC$ for the unoriented angle at $B$; it is $\pi/2$ when either endpoint equals $B$. For every vector $v$ in the model space, let $T_v$ denote translation by $v$. Then $\angle T_v(A)\,T_v(B)\,T_v(C)=\angle ABC$.

Source: [Mathlib, `EuclideanGeometry.angle_const_vadd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Affine.lean#L76 "EuclideanGeometry.angle_const_vadd").
