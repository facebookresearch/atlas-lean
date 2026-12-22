# Characterization of essential matrices by their singular values

The essential matrix is the fundamental matrix of two calibrated cameras written in normalized coordinates. Its special structure, a skew-symmetric matrix times a rotation, is detected exactly by its singular values.

**Essential matrix.** For normalized cameras $P = [I \mid 0]$ and $P' = [R \mid t]$, with $R \in SO(3)$ and $t \ne 0$, the *essential matrix* is

$$E = [t]_\times R = R\,[R^{\mathsf T} t]_\times .$$

Normalized image points $\hat x = K^{-1}x$ and $\hat x' = K'^{-1}x'$ of corresponding points satisfy $\hat x'^{\mathsf T} E \hat x = 0$, and $E = K'^{\mathsf T} F K$ for the fundamental matrix $F$ of $(K[I \mid 0], K'[R \mid t])$. $E$ has $5$ degrees of freedom: $3$ for $R$, $3$ for $t$, minus $1$ for scale.

**Theorem.** Let $E$ be a real $3 \times 3$ matrix. Then $E = [t]_\times R$ for some $R \in SO(3)$ and some $t \in \mathbb R^3 \setminus \{0\}$ if and only if the singular values of $E$ are $(\sigma, \sigma, 0)$ for some $\sigma > 0$. In that case $\sigma = \|t\|$.

The condition $\sigma > 0$ excludes the zero matrix. The zero matrix has singular values $(0, 0, 0)$, two equal and the third zero, but it is not of the form $[t]_\times R$ with $t \ne 0$.

**Example.** For $R = I$ and $t = (0, 0, 1)^{\mathsf T}$, $E = [t]_\times$ has rows $(0, -1, 0)$, $(1, 0, 0)$, $(0, 0, 0)$. Its singular values are $(1, 1, 0)$.

## Depends on

- [Fundamental matrix of two projective cameras](fundamental-matrix.md)
- [Real singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Proof depends on

- [Real singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)
- [Fundamental matrix of two projective cameras](fundamental-matrix.md)
- [Mul Vec cross mul Vec of mem orthogonal Group](../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md)

## Proof sketch

For the forward direction, put $S=[t]_\times$. Then $E E^{\mathsf T}=S S^{\mathsf T}=\|t\|^2 I-tt^{\mathsf T}$ by the vector triple product. This matrix vanishes on $t$ and is multiplication by $\|t\|^2$ on its orthogonal complement. Thus the singular values are $\|t\|,\|t\|,0$.

For the converse, write $E=\sigma U D V^{\mathsf T}$ with $D=\operatorname{diag}(1,1,0)$. Choose $U,V\in SO(3)$ by changing the sign of each third column if needed; the zero singular value leaves $E$ unchanged. Let $e_3=(0,0,1)^{\mathsf T}$, $J=[e_3]_\times$, and take $W$ to be the rotation by $+\pi/2$ around $e_3$. Then $J W^{\mathsf T}=D$. With $t=\sigma Ue_3$ and $R=U W^{\mathsf T} V^{\mathsf T}$, rotation equivariance, $[Ua]_\times = U[a]_\times U^{\mathsf T}$ for $U \in SO(3)$ (the case $\det U = 1$ of $(Ua) \times (Ub) = \det U \cdot U(a \times b)$), gives $[t]_\times R=\sigma U J W^{\mathsf T} V^{\mathsf T}=E$.

## Sources

- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge University Press, 2004, [doi:10.1017/CBO9780511811685](https://doi.org/10.1017/CBO9780511811685), ISBN 978-0-521-54051-3. [Chapter 9, ‘Epipolar Geometry and the Fundamental Matrix’ (authors’ copy)](https://www.robots.ox.ac.uk/~vgg/hzbook/hzbook2/HZepipolar.pdf), Section 9.6: normalized coordinates, the formula E = [t]_× R = R[Rᵀt]_×, Definition 9.16 and equation (9.12), p. 257; Section 9.6.1, Result 9.17 and its proof, pp. 257–258; the normalization remark ‖t‖ = 1 when the Frobenius norm of S is √2, Section 9.6.2, p. 259.
