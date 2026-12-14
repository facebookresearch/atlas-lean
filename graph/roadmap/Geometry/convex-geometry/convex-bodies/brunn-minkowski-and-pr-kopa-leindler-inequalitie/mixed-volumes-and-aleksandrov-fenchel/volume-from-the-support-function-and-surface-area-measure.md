# Volume of a convex body from its support function and surface area measure

For convex bodies $K$ and $L$, the mixed volume $V_1(K,L)$ is $\frac1n$ times the integral of the support function of $L$ over the boundary of $K$, equally against the surface area measure of $K$; for $L=K$ this is the volume of $K$.

Let $n\ge 2$. A convex body in $\mathbb R^n$ is a compact convex set with nonempty interior. The **support function** of a convex body $L$ is the function $h(L,\cdot)$ on $S^{n-1}$ with $h(L,u)=\max_{y\in L}\langle y,u\rangle$: the signed distance from the origin to the hyperplane that supports $L$ with outward normal vector $u$. Write $V_{n-1}$ for the $(n-1)$-dimensional Hausdorff measure normalized to agree with Lebesgue measure on affine subspaces of dimension $n-1$, that is, $\frac{\omega_{n-1}}{2^{n-1}}\mu_H^{n-1}$ with $\mu_H^{n-1}$ the [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md) and $\omega_k$ the volume of the unit ball of $\mathbb R^k$, on $\partial K$ and on $S^{n-1}$. For $x\in\partial K$ where $K$ has a unique outer unit normal, let $u_x$ be it; the integrals below presuppose that this holds at almost all points of $\partial K$. The **surface area measure** $S(K,\cdot)$ is the Borel measure on $S^{n-1}$ with $S(K,E)=V_{n-1}(\{x\in\partial K:u_x\in E\})$.

**Theorem.** For convex bodies $K$ and $L$ in $\mathbb R^n$,

$$
V_1(K,L)=\frac1n\int_{\partial K}h(L,u_x)\,dx=\frac1n\int_{S^{n-1}}h(L,u)\,dS(K,u),
$$

where $dx$ is $V_{n-1}$ on $\partial K$. In particular, for $L=K$,

$$
\operatorname{vol}_n(K)=\frac1n\int_{S^{n-1}}h(K,u)\,dS(K,u)=\frac1n\int_{\partial K}\langle x,u_x\rangle\,dx .
$$

## Depends on

- [Convex set](../../../convex-set.md).
- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md), for the mixed volume $V_1(K,L)$.
- [Euclidean volume](../../symmetric-mahler-volume-bound/euclidean-volume.md), for $\operatorname{vol}_n$.
- [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md), for $V_{n-1}$ on $\partial K$ and $S^{n-1}$.

## Proof sketch

The first statement is the source's equations (18) and (19), which it takes from the integral representations of mixed volumes in Schneider's book. For $L=K$, the limit $nV_1(K,K)=\lim_{\varepsilon\to0^+}\bigl(\operatorname{vol}_n(K+\varepsilon K)-\operatorname{vol}_n(K)\bigr)/\varepsilon$ is the derivative of $(1+\varepsilon)^n\operatorname{vol}_n(K)$ at $\varepsilon=0$, so $V_1(K,K)=\operatorname{vol}_n(K)$, and $h(K,u_x)=\langle x,u_x\rangle$ because the supporting hyperplane with normal $u_x$ passes through $x$.

## Sources

- R. J. Gardner, [*The Brunn–Minkowski inequality*](https://doi.org/10.1090/S0273-0979-02-00941-2), *Bull. Amer. Math. Soc.* 39 (2002), 355–405: p. 355, "convex bodies (compact convex sets with nonempty interiors)"; §2, p. 358, "Lebesgue $k$-dimensional measure $V_k$ in $\mathbb R^n$, $k=1,\ldots,n$, can be identified with $k$-dimensional Hausdorff measure in $\mathbb R^n$", and p. 359, "In this paper $dx$ will denote integration with respect to $V_k$ for the appropriate $k$, and integration over $S^{n-1}$ with respect to $V_{n-1}$ will be denoted by $du$"; §5, p. 364, equation (14), "$nV_1(K,L)=\lim_{\varepsilon\to0^+}\frac{V(K+\varepsilon L)-V(K)}{\varepsilon}$"; §6, p. 366, equations (18) and (19), "$V_1(K,L)=\frac1n\int_{\partial K}h_L(u_x)\,dx$, for convex bodies $K$ and $L$ in $\mathbb R^n$", where "$h_L(u)$ is the support function of the convex body $L$, the function on $S^{n-1}$ giving the signed distance from the origin to the hyperplane supporting $L$ with outward normal vector $u$" and "The vector $u_x$ is again the outer unit normal to $K$ at $x$", and "$V_1(K,L)=\frac1n\int_{S^{n-1}}h_L(u)\,dS(K,u)$", where on p. 367 "the measure $S(K,\cdot)$ is a finite Borel measure in $S^{n-1}$ called the surface area measure of $K$" and, for a Borel set $E\subseteq S^{n-1}$, "the $V_{n-1}$-measure of the set of points $x\in\partial K$ where the outer normal $u_x\in E$". On the unit normals the source says, on p. 366, "Measure-theoretic subtleties are ignored in this description; it is assumed that $f$ and $M$ are such that the various ingredients are properly defined." The source does not state the case $L=K$ separately: it is the page's own consequence of (14), as sketched above. For the integral representations the source refers to R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993, Theorem 5.1.6, which was not consulted. The constant $\omega_{n-1}/2^{n-1}$ is the standard one for the identification of the source; for $n-1=1$ and $n-1=2$ it is $1$ and $\pi/4$, and it is not taken from a source read here.
