# Schoenberg's Euclidean distance matrix theorem

A symmetric matrix of squared interatomic distances with zero diagonal comes from points in Euclidean space exactly when its doubly centered Gram matrix is positive semidefinite, and the smallest possible dimension is that matrix's rank.

Let $n\ge1$ and let $D=(d_{ij})\in\mathbb R^{n\times n}$ be symmetric with $d_{ii}=0$ for all $i$. Call $D$ a *Euclidean distance matrix in dimension $r$* if there are points $x_1,\dots,x_n\in\mathbb R^r$ with $d_{ij}=\lVert x_i-x_j\rVert^2$ for all $i,j$ (squared distances, as produced by molecular distance-geometry data). Let $\mathbf 1\in\mathbb R^n$ be the all-ones vector, $J=I-\frac1n\mathbf 1\mathbf 1^{\mathsf T}$ the centering projection, and

$$G=-\tfrac12\,JDJ$$

the *doubly centered Gram matrix* of $D$.

**Theorem.**

1. $D$ is a Euclidean distance matrix in some dimension if and only if $G$ is positive semidefinite.
2. In that case the smallest $r$ for which $D$ is a Euclidean distance matrix in dimension $r$ is $\operatorname{rank}G\le n-1$.
3. If $G=YY^{\mathsf T}$ with $Y\in\mathbb R^{n\times r}$ (for instance from the spectral decomposition of $G$), the rows $y_1,\dots,y_n$ of $Y$ realize $D$, are centered ($\sum_iy_i=0$), and every realization in $\mathbb R^r$ with $r=\operatorname{rank}G$ is obtained from them by an isometry of $\mathbb R^r$.
4. Equivalently, $D$ is a Euclidean distance matrix iff $u^{\mathsf T}Du\le0$ for every $u\in\mathbb R^n$ with $\mathbf 1^{\mathsf T}u=0$ (conditional negative semidefiniteness).

For example, an embeddable molecule of $n$ atoms in $3$-space corresponds exactly to $G\succeq0$ with $\operatorname{rank}G\le3$.

## Context

Graduate linear algebra and metric geometry: the criterion for realizing prescribed squared distances among finitely many points in a Euclidean space, and the basis of classical multidimensional scaling and of the distance-geometry methods of chemistry that compute molecular conformations from NMR-derived distance bounds. Schoenberg proved the criterion in answer to Fréchet's question on metric spaces embeddable in Hilbert space. The rank-$r$ form of the criterion, with the configuration that classical multidimensional scaling recovers, is [Schoenberg-Young-Householder characterization behind classical MDS](../../../ComputerScience/machine-learning/unsupervised-learning/manifold-learning-and-nonlinear-embeddings/schoenberg-euclidean-distance-matrix-characterization.md).

## Depends on

None.

## Proof depends on

None.

## Proof sketch

If $d_{ij}=\lVert x_i-x_j\rVert^2$, translate so that $\sum_ix_i=0$ and expand $d_{ij}=\lVert x_i\rVert^2+\lVert x_j\rVert^2-2\langle x_i,x_j\rangle$; the terms depending on one index are killed by double centering, so $G_{ij}=\langle x_i,x_j\rangle$, a Gram matrix, positive semidefinite of rank equal to the dimension of the span of the points. Conversely if $G=YY^{\mathsf T}$, then $G\mathbf 1=0$ gives $\sum_iy_i=0$, and $\lVert y_i-y_j\rVert^2=G_{ii}+G_{jj}-2G_{ij}=d_{ij}$ because $d_{ii}=d_{jj}=0$ and $D$ is recovered from $G$ by $d_{ij}=G_{ii}+G_{jj}-2G_{ij}$. Two centered configurations with the same Gram matrix differ by an orthogonal map. (4) follows since $u^{\mathsf T}Gu=-\frac12u^{\mathsf T}Du$ for $u\perp\mathbf 1$ and $G$ vanishes on $\mathbf 1$.

## Sources

- I. J. Schoenberg, *Remarks to Maurice Frechet's Article "Sur La Definition Axiomatique D'Une Classe D'Espace Distances Vectoriellement Applicable Sur L'Espace De Hilbert"*, The Annals of Mathematics 36 (1935), no. 3, 724–732. <https://doi.org/10.2307/1968654>
