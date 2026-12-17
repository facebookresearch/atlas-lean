# The bisector through a segment midpoint

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. For any $a,b\in P$, let $m$ be their midpoint. Their perpendicular bisector is the affine subspace through $m$ with translation vectors $w$ satisfying $\langle b-a,w\rangle=0$. When $a=b$, the normal vector is zero and the definition gives all of $P$.

Source: Mathlib, [PerpBisector, line 40](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/PerpBisector.lean#L40 "AffineSubspace.perpBisector").
