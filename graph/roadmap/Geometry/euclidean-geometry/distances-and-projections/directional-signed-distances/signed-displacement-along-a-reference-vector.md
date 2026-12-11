# Signed displacement along a reference vector

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Choose a translation vector $v$. Write $u(v)=v/\|v\|$ for $v\ne0$ and $u(0)=0$. The signed distance along $v$ is the continuous affine map that sends $p\in P$ to the continuous affine function of $q\in P$ given by

$$q\longmapsto \langle u(v),q-p\rangle.$$

Source: Mathlib, [SignedDist, line 47](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/SignedDist.lean#L47 "signedDist").
