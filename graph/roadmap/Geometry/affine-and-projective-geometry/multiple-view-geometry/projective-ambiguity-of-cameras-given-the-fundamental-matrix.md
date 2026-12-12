# A fundamental matrix determines a camera pair up to a projective transformation

Image correspondences determine the fundamental matrix, and the fundamental matrix determines the pair of camera matrices at best up to right-multiplication by a common projective transformation of space. The theorem shows that this is the full extent of the ambiguity.

**Theorem.** Let $(P, P')$ and $(\tilde P, \tilde P')$ be two pairs of projective cameras, each pair with distinct centres.

1. *(Invariance.)* For every invertible real $4 \times 4$ matrix $H$, the pairs $(P, P')$ and $(PH, P'H)$ have the same fundamental matrix.
2. *(Only ambiguity.)* If $(P, P')$ and $(\tilde P, \tilde P')$ have the same fundamental matrix $F$, there is an invertible real $4 \times 4$ matrix $H$ with $\tilde P = PH$ and $\tilde P' = P'H$, as camera matrices up to scale.

In particular, every pair with fundamental matrix $F$ is projectively equivalent to a canonical pair $[I \mid 0]$, $[M \mid m]$, whose fundamental matrix is $[m]_\times M$.

The two statements match a parameter count. Two cameras carry $11 + 11 = 22$ degrees of freedom and a projective frame of space carries $15$. The remaining $22 - 15 = 7$ are the degrees of freedom of $F$.

## Depends on

- [Fundamental matrix of two projective cameras](fundamental-matrix.md)

## Proof depends on

- [Fundamental matrix of two projective cameras](fundamental-matrix.md)

## Expansion

Proof outline (Hartley–Zisserman, Section 9.5.2): (1) Invariance: PX = (PH)(H^{-1}X), so matched points for (P,P') are matched for (PH,P'H). (2) Reduce both pairs to canonical form [I | 0] by right-multiplying with the inverse of P completed to an invertible 4 × 4 matrix. (3) Lemma 9.11: if [a]_× A = [ã]_× Ã has rank 2, then ã = ka and Ã = k^{-1}(A + a v^T) for some k ≠ 0 and v ∈ R^3, using a^T F = 0, ã^T F = 0 and rank 2. (4) H = [[k^{-1} I, 0], [k^{-1} v^T, k]] satisfies PH = k^{-1} P̃ and P'H = P̃'.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685), ISBN 978-0-521-54051-3. [Chapter 9, ‘Epipolar Geometry and the Fundamental Matrix’ (authors’ copy)](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.5: Result 9.8 (with proof), Result 9.9 and the canonical form, pp. 253–254; Theorem 9.10, Lemma 9.11 and the proof of Theorem 9.10 including the matrix H and the degree-of-freedom count, pp. 254–255.
