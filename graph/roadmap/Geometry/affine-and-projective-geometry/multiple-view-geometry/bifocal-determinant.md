# Determinant form of the epipolar constraint

Let $A_i$ and $A_j$ be two real projective cameras with distinct centres, and let $F$ be the fundamental matrix of the ordered pair $(A_i,A_j)$. Let $p_i$ and $p_j$ be nonzero homogeneous coordinate columns for points of their respective image planes. Then the epipolar constraint $p_j^{\mathsf T}Fp_i=0$ holds if and only if the bifocal determinant vanishes:

$$
\det\begin{pmatrix} A_i & p_i & 0 \\ A_j & 0 & p_j \end{pmatrix}=0.
$$

Here each camera block has size $3\times4$, so the determinant is of size $6\times6$.

Sources:

- The two-view constraint as stated in S. Agarwal, A. Pryhuber and R. R. Thomas, *Ideals of the Multiview Variety*, §2, equation (2), p. 3, and the discussion of the bifocal ideal on p. 4, *IEEE Transactions on Pattern Analysis and Machine Intelligence* 43 (2021), 1279–1292.
- As stated in J. Kileel and K. Kohn, [*Snapshot of Algebraic Vision*, §3.1, eq. (3.2) and Example 3.1, p. 8](https://arxiv.org/pdf/2210.11443v2#page=8): the two-camera determinant gives the fundamental-matrix equation.
- S. Agarwal, T. Duff, M. Lieblich and R. R. Thomas, [*An Atlas for the Pinhole Camera*, §4, Example 4.2, p. 20](https://arxiv.org/pdf/2206.13468v1#page=20), for the single specialized bifocal generator when the centres are distinct.

## Depends on

- [Focal ideals of a camera arrangement](focal-ideals.md)
- [Fundamental matrix of two projective cameras](fundamental-matrix.md)

## Proof depends on

- [Focal ideals of a camera arrangement](focal-ideals.md)
- [Fundamental matrix of two projective cameras](fundamental-matrix.md)
