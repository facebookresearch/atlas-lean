# Integral representation of the mixed volume $V_1(K,L)$

For convex bodies $K$ and $L$, the mixed volume $V_1(K,L)$ is $\frac1n$ times the integral of the support function of $L$ over the boundary of $K$, equally against the surface area measure of $K$; for $L=K$ this is the volume of $K$.

Let $n\ge 2$. A convex body in $\mathbb R^n$ is a compact convex set with nonempty interior. Write $V_1(K,L)=V(K,\ldots,K,L)$, with $n-1$ copies of $K$, for the mixed volume $V$ of [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md). The **support function** of a convex body $L$ is the function $h(L,\cdot)$ on $S^{n-1}$ with $h(L,u)=\max_{y\in L}\langle y,u\rangle$: the signed distance from the origin to the hyperplane that supports $L$ with outward normal vector $u$. Write $\mathcal H^{n-1}$ for the $(n-1)$-dimensional Hausdorff measure on $\partial K$ and on $S^{n-1}$, normalized to agree with Lebesgue measure on affine subspaces of dimension $n-1$, that is, $\mathcal H^{n-1}=\frac{\omega_{n-1}}{2^{n-1}}\mu_H^{n-1}$ with $\mu_H^{n-1}$ the [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md) and $\omega_k$ the volume of the unit ball of $\mathbb R^k$. For $x\in\partial K$ where $K$ has a unique outer unit normal, let $u_x$ be it; the other points of $\partial K$ form a set of $\mathcal H^{n-1}$-measure zero, so the integrals below and $S(K,\cdot)$ are well defined. The **surface area measure** $S(K,\cdot)$ is the Borel measure on $S^{n-1}$ with $S(K,E)=\mathcal H^{n-1}(\{x\in\partial K:u_x\in E\})$.

**Theorem.** For convex bodies $K$ and $L$ in $\mathbb R^n$,

$$
V_1(K,L)=\frac1n\int_{\partial K}h(L,u_x)\,dx=\frac1n\int_{S^{n-1}}h(L,u)\,dS(K,u),
$$

where $dx$ is $\mathcal H^{n-1}$ on $\partial K$. In particular, for $L=K$,

$$
\operatorname{vol}_n(K)=\frac1n\int_{S^{n-1}}h(K,u)\,dS(K,u)=\frac1n\int_{\partial K}\langle x,u_x\rangle\,dx .
$$

## Depends on

- [Convex set](../../../convex-set.md).
- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md), for the mixed volume $V$.
- [Euclidean volume](../../symmetric-mahler-volume-bound/euclidean-volume.md), for $\operatorname{vol}_n$.
- [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md), for $\mathcal H^{n-1}$ on $\partial K$ and $S^{n-1}$.

## Proof sketch

The first statement is the source's equations (18) and (19), which it takes from the integral representations of mixed volumes in Schneider's book. For $L=K$, the limit $nV_1(K,K)=\lim_{\varepsilon\to0^+}\bigl(\operatorname{vol}_n(K+\varepsilon K)-\operatorname{vol}_n(K)\bigr)/\varepsilon$ is the derivative of $(1+\varepsilon)^n\operatorname{vol}_n(K)$ at $\varepsilon=0$, so $V_1(K,K)=\operatorname{vol}_n(K)$, and $h(K,u_x)=\langle x,u_x\rangle$ because the supporting hyperplane with normal $u_x$ passes through $x$.

## Sources

- R. J. Gardner, [*The Brunn–Minkowski inequality*](https://doi.org/10.1090/S0273-0979-02-00941-2), *Bull. Amer. Math. Soc.* 39 (2002), 355–405: p. 355 and §2, pp. 358–359, for the setting and normalization; §5, equation (14), p. 364, for mixed volumes; §6, equations (18)–(19), pp. 366–367, for integration against outer normals and surface area measure. The source does not state the case $L=K$ separately: it is the page's own consequence of (14), as sketched above. For the integral representations the source refers to R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993, Theorem 5.1.6, which was not consulted.
- L. Simon, *Introduction to Geometric Measure Theory* (the Tsinghua lectures, © 2014), [PDF](https://web.stanford.edu/class/math285/ts-gmt.pdf), SHA-256 `e4e2367b5a0555feed16712061b39b534fe554f0c920bb609ab983f3e698b88d`, Chapter 1, §2, equations 2.1–2.2 (p. 9) and Theorem 2.9 (p. 11). For covers weighted by the $k$th power of the diameter, multiplication by $\omega_k/2^k$ gives the normalization agreeing with Lebesgue measure on $k$-dimensional affine subspaces.
- P. M. Gruber, *Convex and Discrete Geometry*, Grundlehren der mathematischen Wissenschaften 336, Springer, 2007, [doi:10.1007/978-3-540-71133-9](https://doi.org/10.1007/978-3-540-71133-9), §5.1, pp. 68–69, Theorem 5.1 (Anderson and Klee), and the proof of Theorem 5.5, p. 75. The full-dimensional case is the one with nonempty interior. For the convex body $K$ above, Anderson and Klee's result (Theorem 5.1) says that the boundary points admitting more than one supporting hyperplane form a countable union of sets of finite $(n-2)$-dimensional Hausdorff measure. Hence they have zero $(n-1)$-dimensional Hausdorff measure.
