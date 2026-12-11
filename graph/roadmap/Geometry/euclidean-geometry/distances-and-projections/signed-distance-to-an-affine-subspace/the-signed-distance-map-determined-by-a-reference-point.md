# The signed-distance map determined by a reference point

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $S$ be a nonempty affine subspace with direction $U$. Assume each translation vector has a decomposition into a vector in $U$ and a vector in $U^\perp$. Write $\pi_S$ for orthogonal projection onto $S$. Fix a reference point $r$ in $P$. Set $n=r-\pi_S(r)$ and choose a point $a\in S$. The signed distance from $S$ towards $r$ is the continuous real affine map $D_{S,r}:P\to\mathbb R$ given by

$$D_{S,r}(x)=\langle u(n),x-a\rangle,\qquad u(n)=\begin{cases}n/\|n\|&n\ne0,\\0&n=0.\end{cases}$$

Source: Mathlib, [SignedDist, line 240](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/SignedDist.lean#L240 "AffineSubspace.signedInfDist").
