# Linear last-column minimizer for the reduced bending form

Fix a symmetric positive-definite $2\times2$ matrix $S$ and put $A=\operatorname{diag}(S,1)$. Let $W:\mathbb R^{3\times3}\to[0,\infty)$ be $C^2$ near $\mathrm{SO}(3)A$, with $W(A)=0$, $W(RF)=W(F)$ for every $R\in\mathrm{SO}(3)$ and every $F$, and $W(F)\ge c_0\operatorname{dist}^2(F,\mathrm{SO}(3)A)$ for a constant $c_0>0$. Here $\mathrm{SO}(3)$ is the group of orthogonal matrices of determinant one, and distance uses the Frobenius norm. Set $Q_3(F)=D^2W(A)[F,F]$. For $M\in\mathbb R^{2\times2}$ define $Q_2(M)$ as the minimum of $Q_3(F)$ over matrices $F$ whose upper-left $2\times2$ block is $M$. There is a linear map $c:\mathbb R^{2\times2}\to\mathbb R^3$ such that, for every $M$,

$$
Q_2(M)=Q_3\left(\begin{pmatrix}M&0\\0&0\end{pmatrix}+c(M)\otimes e_3\right).
$$

The zero blocks embed $M$ in a $3\times3$ matrix, $e_3=(0,0,1)^{\mathsf T}$, and $c(M)\otimes e_3$ has last column $c(M)$ and all other columns zero.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)

## Proof depends on

None.

## Sources

- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", ESAIM: Control, Optimisation and Calculus of Variations 17 (2011), 1158–1173, doi:10.1051/cocv/2010039; arXiv:0907.1857v1, Section 6, Lemma 6.2, last equality of (6.5), p. 15.
