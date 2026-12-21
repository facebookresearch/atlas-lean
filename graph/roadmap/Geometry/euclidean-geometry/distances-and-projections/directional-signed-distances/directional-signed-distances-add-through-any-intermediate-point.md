# Directional signed distances add through any intermediate point

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Write $u(v)=v/\|v\|$ for $v\ne0$ and $u(0)=0$. For a vector $v$ and points $p,q$, write $D_v(p,q)=\langle u(v),q-p\rangle$. For all $p,q,r\in P$ and all such $v$,

$$D_v(p,q)+D_v(q,r)=D_v(p,r).$$

Source: Mathlib, [SignedDist, line 115](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/SignedDist.lean#L115 "signedDist_triangle").
