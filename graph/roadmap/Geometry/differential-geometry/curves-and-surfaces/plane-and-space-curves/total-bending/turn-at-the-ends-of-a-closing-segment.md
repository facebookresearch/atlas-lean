# Turn at the ends of a closing segment

Let $c:[a,b]\to\mathbb R^3$ be a smooth regular arc, $a<b$, from $p$ to $q\ne p$. Put $w=(q-p)/\|q-p\|$ and let $u,v$ be the forward unit tangents at $a,b$, respectively, using one-sided velocities. Write $\angle$ for the unsigned angle in $[0,\pi]$ and $\Phi$ for total curvature, the integral of curvature against arclength on a smooth arc.

Let $\widehat c$ traverse $c$ and then the segment from $q$ to $p$, counting both joints cyclically. The turns at $q$ and $p$ are $\pi-\angle(v,w)$ and $\pi-\angle(u,w)$, respectively. Thus the total curvature including corners is

$$\Phi(\widehat c)=\Phi(c)+(\pi-\angle(v,w))+(\pi-\angle(u,w)).$$

## Depends on

- [Bending along arcs and across joints](joints.md)
- [The angle from the normalised inner product](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)

## Proof depends on

- [Angle after negating the second vector](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angle-after-negating-the-second-vector.md)
- [Angle after negating the first vector](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angle-after-negating-the-first-vector.md)
- [Symmetry of the vector angle](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/symmetry-of-the-vector-angle.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §1D, p. 13, §§4A–B, pp. 40–42, especially the cyclic sum on p. 41 and the two corner terms in the proof of Lemma 4.2 on p. 42.
