# Mod-2 almost minimization in concentric annuli

Let $(M^{n+1},g)$ be a closed smooth Riemannian manifold with $n\ge 1$, and fix an isometric embedding into Euclidean space. Write $G_n(M)$ for the bundle of unoriented tangent $n$-planes. An $n$-varifold is a finite nonnegative Radon measure on $G_n(M)$; its weight measure $\|V\|$ on $M$ is its pushforward by the base-point projection. For an open set $U\subset M$, let $\mathbf F_U(V,W)$ be the supremum of $\left|\int f\,dV-\int f\,dW\right|$ over functions on $G_n(M)$ with compact support in $G_n(U)$, supremum norm at most $1$, and Lipschitz constant at most $1$. Use the distance inherited by representing a plane by its Euclidean base point and its orthogonal projection matrix.

A relative cycle in $U$ is an integral flat $n$-chain mod $2$ supported in $M$, with finite mass and finite-mass boundary supported in $M\setminus U$. Use the chains themselves as representatives. For such a chain $T$, let $|T|$ be the varifold obtained by assigning its normalized $n$-dimensional Hausdorff mass to its approximate tangent planes, and let $\mathbf M(T)=\|\,|T|\,\|(M)$.

For $\varepsilon,\delta>0$, an $(\varepsilon,\delta)$-deformation of $T$ in $U$ is a finite sequence of relative cycles $T_0,\ldots,T_N$, with $N\ge 1$ and $T_0=T$, such that for every $1\le i\le N$ the support of $T_i-T$ is contained in $U$, $\mathbf M(T_i-T_{i-1})\le\delta$, and $\mathbf M(T_i)\le\mathbf M(T)+\delta$. Its last chain must satisfy $\|\,|T_N|\,\|(U)<\|\,|T|\,\|(U)-\varepsilon$.

The varifold $V$ is mod-$2$ almost minimizing in concentric annuli if for every $p\in M$ there is an $r>0$ such that, for every $0<s<r$ and every $\varepsilon>0$, the open set $U=\{y\in M:s<|y-p|<r\}$ admits a relative cycle $T$ and a $\delta>0$ for which $\mathbf F_U(V,|T|)<\varepsilon$ and $T$ has no $(\varepsilon,\delta)$-deformation in $U$. Here $|y-p|$ is Euclidean distance in the fixed embedding.

## Depends on

- [Hausdorff measure](../../../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

None.

## Sources

- F. C. Marques and A. Neves, "Morse index of multiplicity one min-max minimal hypersurfaces", Advances in Mathematics 378 (2021), 107527, doi:10.1016/j.aim.2020.107527; arXiv:1803.04273v2, Section 4, Definitions 4.2–4.3 and the preceding deformation definition, p. 17.
