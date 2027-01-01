# A fundamental matrix determines a camera pair up to a projective transformation

Sufficiently many image correspondences in general position can determine the fundamental matrix up to scale, and the fundamental matrix determines the pair of camera matrices at best up to right-multiplication by a common projective transformation of space. The theorem shows that this is the full extent of the ambiguity.

**Theorem.** Let $(P, P')$ and $(\tilde P, \tilde P')$ be two pairs of projective cameras, each pair with distinct centres.

1. *(Invariance.)* For every invertible real $4 \times 4$ matrix $H$, the pairs $(P, P')$ and $(PH, P'H)$ have the same fundamental matrix.
2. *(Only ambiguity.)* If $(P, P')$ and $(\tilde P, \tilde P')$ have the same fundamental matrix $F$, there is an invertible real $4 \times 4$ matrix $H$ with $\tilde P = PH$ and $\tilde P' = P'H$, as camera matrices up to scale.

In particular, every pair with fundamental matrix $F$ is projectively equivalent to a canonical pair $[I \mid 0]$, $[M \mid m]$, whose fundamental matrix is $[m]_\times M$.

The two statements match a parameter count. Two cameras carry $11 + 11 = 22$ degrees of freedom and a projective frame of space carries $15$. The remaining $22 - 15 = 7$ are the degrees of freedom of $F$.

## Depends on

- [Fundamental matrix of two projective cameras](fundamental-matrix.md)

## Proof depends on

- [Fundamental matrix of two projective cameras](fundamental-matrix.md)
- [A world coordinate change puts a projective camera in canonical form](projective-camera-canonical-form.md)
- [Ambiguity of a rank-two cross-product factorization](rank-two-cross-product-factorization-ambiguity.md)

## Expansion


For invariance, $PX=(PH)(H^{-1}X)$ and the corresponding identity for $P'$ show that the two camera pairs produce the same image correspondences (Result 9.8, p. 254). For the converse, [camera normalization](projective-camera-canonical-form.md) puts the first camera in each pair in the form $[I_3\mid 0]$. Result 9.9 (p. 254) then gives the cross-product formula for each normalized pair, and the [rank-two factorization lemma](rank-two-cross-product-factorization-ambiguity.md) describes how the factors can differ when the products agree exactly. The remaining step is to account for the overall scale of the fundamental matrix and carry the block transformation from the proof of Theorem 9.10 (p. 255) back to the original world coordinates.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685), ISBN 978-0-521-54051-3. [Chapter 9, ‘Epipolar Geometry and the Fundamental Matrix’ (authors’ copy)](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.5: Result 9.8 (with proof), Result 9.9 and the canonical form, pp. 253–254; Theorem 9.10, Lemma 9.11 and the proof of Theorem 9.10 including the matrix H and the degree-of-freedom count, pp. 254–255.
