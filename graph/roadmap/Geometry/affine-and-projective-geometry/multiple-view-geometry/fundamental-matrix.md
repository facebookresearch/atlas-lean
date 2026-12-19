# Fundamental matrix of two projective cameras

The fundamental matrix encodes the epipolar geometry of two views. It is a rank-2 matrix $F$ with $x'^{\mathsf T} F x = 0$ for every pair of image points $x \leftrightarrow x'$ that are images of one point in space. It can therefore be estimated from image correspondences alone, without knowing the cameras.

**Setting.** Points of the projective plane and of projective $3$-space are written as nonzero homogeneous vectors in $\mathbb R^3$ and $\mathbb R^4$, determined up to a nonzero scalar. A *projective camera* is a real $3 \times 4$ matrix $P$ of rank $3$, determined up to scale. Away from its centre, it maps a space point $X$ to the image point represented by $PX$. Its *centre* $C$ spans the null space, $PC = 0$. For $a \in \mathbb R^3$, $[a]_\times$ is the skew-symmetric matrix with $[a]_\times b = a \times b$. $P^{+}$ denotes the pseudo-inverse, so $PP^{+} = I$.

**Definition.** Let $P, P'$ be projective cameras with distinct centres $C \ne C'$, and let $e' = P'C$ be the *epipole* in the second image. The *fundamental matrix* of the ordered pair $(P, P')$ is

$$F = [e']_\times\, P' P^{+},$$

taken up to a nonzero scalar. A pair of image points $x \leftrightarrow x'$ *corresponds* if $x = PX$ and $x' = P'X$ for some space point $X$.

**Properties.**

1. *Correspondence condition.* $x'^{\mathsf T} F x = 0$ for every corresponding pair. Conversely, if $x'^{\mathsf T} F x = 0$, the back-projected rays of $x$ and $x'$ are coplanar. For cameras with non-coincident centres, $F$ is the unique homogeneous $3 \times 3$ matrix of rank $2$ with this property for all corresponding pairs.
2. *Epipolar lines and epipoles.* For $x \ne e$, $l' = Fx$ is the epipolar line of $x$ in the second image; for $x' \ne e'$, $l = F^{\mathsf T} x'$ is the corresponding line in the first. $Fe = 0$ and $F^{\mathsf T} e' = 0$, where $e = PC'$.
3. *Transpose.* $F^{\mathsf T}$ is the fundamental matrix of $(P', P)$.
4. *Degrees of freedom.* $F$ has $7$ degrees of freedom: $8$ independent ratios minus the condition $\det F = 0$.
5. *Calibrated pair.* For $P = K[I \mid 0]$ and $P' = K'[R \mid t]$, let $K,K'$ be invertible calibration matrices, $R \in SO(3)$ a rotation and $t \in \mathbb R^3 \setminus \{0\}$ the translation. Writing $\sim$ for equality up to a nonzero scalar, we have

    $$F \sim K'^{-\mathsf T}\,[t]_\times\, R\, K^{-1} \sim [K' t]_\times\, K' R K^{-1}, \qquad e \sim K R^{\mathsf T} t,\quad e' \sim K' t.$$

If $C = C'$, the formula gives $F = 0$, so the definition requires distinct centres.

## Depends on

- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Proof depends on

None.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685), ISBN 978-0-521-54051-3. [Chapter 9, ‘Epipolar Geometry and the Fundamental Matrix’ (authors’ copy)](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.2: Result 9.1, equation (9.1) and Example 9.2 (equations (9.2)–(9.4)), pp. 242–244; Result 9.3 and Definition 9.4, p. 245; properties (i)–(v) and Table 9.1, pp. 245–246.
