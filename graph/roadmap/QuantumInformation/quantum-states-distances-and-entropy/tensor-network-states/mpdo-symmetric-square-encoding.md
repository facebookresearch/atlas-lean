# Symmetric-square encoding for the MPDO reduction

Given five matrices $Y_1,\ldots,Y_5\in\mathbb Z^{3\times3}$, write $e_0,e_1,e_2$ for the standard basis of $\mathbb C^3$. Use the ordered basis of the subspace fixed by interchange of the two tensor factors consisting of $e_j\otimes e_j$ for $j=0,1,2$, followed by $e_j\otimes e_k+e_k\otimes e_j$ for $0\le j<k\le2$ in lexicographic order. Let $V$ be the $9\times6$ matrix of these columns in the standard tensor product basis, and let $V^+=(V^{\mathsf T}V)^{-1}V^{\mathsf T}$. Define $S(Y)=V^+(Y\otimes Y)V$, where $Y\otimes Y$ sends $x\otimes y$ to $Yx\otimes Yy$. Let $E$ be the $6\times6$ diagonal matrix with first diagonal entry $1$ and all others $0$. The encoding is the ordered tuple of block-diagonal matrices

$$
A_i=S(Y_i)\oplus(1)\quad(1\le i\le5),\qquad A_6=E\oplus(1),\qquad A_7=E\oplus(-1),
$$

where $(1)$ and $(-1)$ are one-by-one matrices. The operator $Y\otimes Y$ preserves the subspace fixed by the interchange. In the chosen basis, the coefficient of $e_j\otimes e_k+e_k\otimes e_j$ is the ordinary $(j,k)$ tensor coordinate, so each $S(Y_i)$ is integral. Normalizing the six basis vectors gives orthonormal coordinates for the same construction and conjugates all seven matrices by a single change of basis.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García, "Fundamental limitations in the purifications of tensor networks", Journal of Mathematical Physics 57(7), 071902 (2016), doi:10.1063/1.4954983; arXiv:1512.05709v2, Section II, proof of Lemma 3, Equations (5)–(8), pp. 2–3 (construction written in integral coordinates).
