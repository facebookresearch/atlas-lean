# Joint image map of a camera arrangement

Let $A_1,\ldots,A_n$ be real projective cameras, represented by $3\times4$ matrices of rank $3$. The focus $c_i$ of camera $i$ is the projective point represented by its kernel. Write $[q]$ for the point with homogeneous coordinate vector $q$.

The **joint image map** sends one world point to its images in all $n$ cameras:

$$
\phi_A:\mathbb P^3_{\mathbb R}\setminus\{c_1,\ldots,c_n\}\longrightarrow(\mathbb P^2_{\mathbb R})^n,
\qquad [q]\longmapsto ([A_1q],\ldots,[A_nq]).
$$

Its image is the **joint image**. The foci are excluded because $A_iq=0$ at $c_i$, and the zero vector represents no image point.

Sources:

- The image formation map and the terminology for its image as stated in S. Agarwal, A. Pryhuber and R. R. Thomas, *Ideals of the Multiview Variety*, arXiv:1812.09470v2, §1, p. 1; published in *IEEE Transactions on Pattern Analysis and Machine Intelligence* 43 (2021), 1279–1292.
- As stated in J. Kileel and K. Kohn, [*Snapshot of Algebraic Vision*, arXiv:2210.11443v2, p. 4 and §3, eq. (3.1), p. 7](https://arxiv.org/pdf/2210.11443v2#page=7) (published in [*Combinatorial, Computational, and Applied Algebraic Geometry* (2025), 323–363](https://doi.org/10.1090/pspum/111/02050)): the camera map is undefined at its centre, and the joint image is the image of the simultaneous camera map.

## Depends on

- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)
- [Fundamental matrix of two projective cameras](fundamental-matrix.md) (the projective camera and its centre)

## Proof depends on

- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md) (the kernel of each camera matrix is one-dimensional)
