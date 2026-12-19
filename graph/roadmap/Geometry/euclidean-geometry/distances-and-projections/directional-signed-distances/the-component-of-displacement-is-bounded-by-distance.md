# The component of displacement is bounded by distance

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Write $u(v)=v/\|v\|$ for $v\ne0$ and $u(0)=0$. For a vector $v$ and points $p,q$, write $D_v(p,q)=\langle u(v),q-p\rangle$. For every $v,p,q$ one has $|D_v(p,q)|\le d(p,q)$.

Source: Mathlib, [SignedDist, line 160](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/SignedDist.lean#L160 "abs_signedDist_le_dist").
