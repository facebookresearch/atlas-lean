# Squared distance along a parametrised line

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Take $a,b\in P$, a translation vector $v$ (possibly zero) and $t\in\mathbb R$. The point $a+tv$ has squared distance from $b$ given by

$$d(a+tv,b)^2=\langle v,v\rangle t^2+2\langle v,a-b\rangle t+\langle a-b,a-b\rangle.$$

Source: Mathlib, [Basic, line 120](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Basic.lean#L120 "EuclideanGeometry.dist_smul_vadd_sq").
