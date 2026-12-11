# Directional signed distances

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Choose a translation vector $v$. Write $u(v)=v/\|v\|$ for $v\ne0$ and $u(0)=0$. The signed distance along $v$ is the continuous affine map that sends $p\in P$ to the continuous affine function of $q\in P$ given by

$$q\longmapsto \langle u(v),q-p\rangle.$$

## Idea

Instead of measuring the full displacement, measure just its component along a chosen arrow. Keeping the sign makes these measurements add along a path.

## Statements

- [Signed displacement along a reference vector](signed-displacement-along-a-reference-vector.md)
- [Directional signed distances add through any intermediate point](directional-signed-distances-add-through-any-intermediate-point.md)
- [The component of displacement is bounded by distance](the-component-of-displacement-is-bounded-by-distance.md)
