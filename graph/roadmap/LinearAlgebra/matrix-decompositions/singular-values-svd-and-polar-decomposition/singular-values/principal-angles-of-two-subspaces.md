# Principal angles of two subspaces of the same dimension

Let $1\le r\le d$, write $\langle x,y\rangle=x^*y$ on $\mathbb C^d$, and let $U$ and $V$ be subspaces of $\mathbb C^d$ of dimension $r$. An orthonormal frame of $U$ is a linear map $E:\mathbb C^r\to\mathbb C^d$ with $E^*E=I$ and image $U$. Let $E$ and $F$ be orthonormal frames of $U$ and $V$.

1. The [singular values](singular-values.md) $\sigma_0\ge\dots\ge\sigma_{r-1}$ of the $r\times r$ matrix $E^*F$ lie in $[0,1]$ and do not depend on the choice of the frames. The **principal angles** of $U$ and $V$ are the numbers $\theta_1\ge\theta_2\ge\dots\ge\theta_r$ in $[0,\pi/2]$ with $\cos\theta_i=\sigma_{r-i}$. Write $\theta(U,V)=(\theta_1,\ldots,\theta_r)$.
2. $|\det(E^*F)|=\prod_{i=1}^r\cos\theta_i$, and this number does not depend on the choice of the frames.
3. There are orthonormal bases $e_1,\ldots,e_r$ of $U$ and $f_1,\ldots,f_r$ of $V$ with $\langle e_i,f_k\rangle=\delta_{ik}\cos\theta_i$.
4. $\theta(V,U)=\theta(U,V)$, and $\theta(U,U)=0$.

The angles are listed in decreasing order, so $\theta_1$ is the largest.

## Depends on

- [Singular values of a linear map](singular-values.md)

## Proof depends on

- [Singular value decomposition of a complex matrix](../singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md), for item 3

## Expansion

The proof compares two frames of one subspace by a unitary matrix. A source check compares the definition with the cited book.

## Sources

- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press, 2013, Section 6.4 (not read; unverified), for principal angles, as background.

The statement in this form and its proof are derived here.
