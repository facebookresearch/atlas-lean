# Reduction of metric rigidity to Euclidean rigidity on a transformed domain

Let $U\subset\mathbb R^3$ be a nonempty bounded open set and let $g$ be a smooth symmetric positive-definite metric up to its boundary. Write $A(x)=g(x)^{1/2}$ for the positive-definite square root and $\mathcal F(x)=\{RA(x):R\in\mathrm{SO}(3)\}$, where $\mathrm{SO}(3)$ consists of the orthogonal matrices of determinant one. Distances between matrices use the Frobenius norm. Fix $x_0\in U$ and put $A_0=A(x_0)$ and $V=A_0U$. Suppose there is $K_V>0$ such that for every $v\in W^{1,2}(V;\mathbb R^3)$ some $R\in\mathrm{SO}(3)$ satisfies $\|\nabla v-R\|_{L^2(V)}\le K_V\|\operatorname{dist}(\nabla v,\mathrm{SO}(3))\|_{L^2(V)}$. Then for each $u\in W^{1,2}(U;\mathbb R^3)$ there is $R\in\mathrm{SO}(3)$ such that

$$
\int_U |\nabla u-RA_0|^2\,dx\le C\left(\int_U\operatorname{dist}^2(\nabla u(x),\mathcal F(x))\,dx+\int_U|A(x)-A_0|^2\,dx\right),
$$

where $C$ depends only on $K_V$ and the $L^\infty$ bounds of $g$ and $g^{-1}$. For a bounded connected Lipschitz domain $U$, let $d_U(x,y)$ be the infimum of lengths of rectifiable curves in $U$ joining $x$ to $y$, and put $L_U=\sup_{x\ne y\in U} d_U(x,y)/|x-y|$. The same estimate holds with the last integral replaced by $\|\nabla g\|_{L^\infty(U)}^2(\operatorname{diam}U)^2|U|$ and with $C$ allowed to depend additionally on $L_U$. Here $\operatorname{diam}U$ is the Euclidean diameter and $|U|$ is Lebesgue volume. The constants can be chosen unchanged under rescaling of the domain with the metric field carried along by reparametrization. They are uniform when the metric bounds and $K_V$ are uniform and the rescaled domains are bi-Lipschitz equivalent to a fixed bounded connected Lipschitz domain with uniform bounds on the Lipschitz constants of the maps and their inverses.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)

## Proof depends on

None.

## Sources

- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", ESAIM: Control, Optimisation and Calculus of Variations 17 (2011), 1158–1173, doi:10.1051/cocv/2010039; arXiv:0907.1857v1, Section 4, proof of Theorem 2.3, p. 10.
