# Determinant form of the epipolar constraint

Let $A_i$ and $A_j$ be two real projective cameras with distinct centres. Let $p_i$ and $p_j$ be nonzero homogeneous coordinate columns for points of their respective image planes. The epipolar constraint for this pair of points is the vanishing of the bifocal determinant:

$$
\det\begin{pmatrix} A_i & p_i & 0 \\ A_j & 0 & p_j \end{pmatrix}=0.
$$

Here each camera block has size $3\times4$, so the determinant is of size $6\times6$.

Source: The two-view constraint as stated in S. Agarwal, A. Pryhuber and R. R. Thomas, [*Ideals of the Multiview Variety*, §2, equation (2), p. 3, and the discussion of the bifocal ideal on p. 4](https://arxiv.org/pdf/1812.09470v2#page=4), *IEEE Transactions on Pattern Analysis and Machine Intelligence* 43 (2021), 1279–1292.

## Depends on

- [Focal ideals of a camera arrangement](focal-ideals.md)
- [Fundamental matrix of two projective cameras](fundamental-matrix.md)

## Proof depends on

- [Focal ideals of a camera arrangement](focal-ideals.md)
- [Fundamental matrix of two projective cameras](fundamental-matrix.md)
