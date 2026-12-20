# Where a line returns to its starting distance

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Fix $a,b\in P$ and a **nonzero** translation vector $v$. For any $t\in\mathbb R$,

$$d(a+tv,b)=d(a,b)\quad\Longleftrightarrow\quad t=0\ \text{or}\ t=-\frac{2\langle v,a-b\rangle}{\langle v,v\rangle}.$$

Source: Mathlib, [Basic, line 129](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Basic.lean#L129 "EuclideanGeometry.dist_smul_vadd_eq_dist").
