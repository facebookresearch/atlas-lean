# Determinant form of the epipolar constraint

Let $A_1,A_2$ be real $3\times 4$ camera matrices of rank $3$ with distinct centres. For homogeneous coordinate columns $x_1,x_2$ of points in their respective image planes, form the $6\times 6$ matrix

$$
M_A=\begin{pmatrix} A_1 & x_1 & 0 \\ A_2 & 0 & x_2 \end{pmatrix}.
$$

Its determinant is a bilinear form in $x_1,x_2$. The matrix $F\in\mathbb R^{3\times 3}$ representing this form by $\det M_A=x_2^{\mathsf T}F x_1$ is the matrix which Kileel and Kohn call the fundamental matrix. The equation $\det M_A=0$ defines the multiview hypersurface in $\mathbb P^2_{\mathbb R}\times\mathbb P^2_{\mathbb R}$, the Zariski closure of the joint image.

Sources:

- As stated in J. Kileel and K. Kohn, [*Snapshot of Algebraic Vision*, arXiv:2210.11443v2, §3.1, eq. (3.2) and Example 3.1, p. 8](https://arxiv.org/pdf/2210.11443v2#page=8); published in [*Combinatorial, Computational, and Applied Algebraic Geometry* (2025), 323–363](https://doi.org/10.1090/pspum/111/02050).
- S. Agarwal, A. Pryhuber and R. R. Thomas, *Ideals of the Multiview Variety*, arXiv:1812.09470v2, §2, equation (2), p. 3, and the discussion of the bifocal ideal on p. 4; published in *IEEE Transactions on Pattern Analysis and Machine Intelligence* 43 (2021), 1279–1292.

## Depends on

- [Joint image map of a camera arrangement](joint-image-map.md)

## Proof depends on

- [Focal ideals of a camera arrangement](focal-ideals.md) (the two-camera block determinant)
