# Volume of a convex body from its support function and surface area measure

The volume of a convex body is $\frac1n$ times the integral of its support function against its surface area measure, and equally $\frac1n$ times the integral over its boundary of the position vector against the outer unit normal.

Let $n\ge 2$ and let $K$ be a convex body in $\mathbb R^n$, that is, a compact convex set with nonempty interior. Its **support function** is the function $h(K,\cdot)$ on $S^{n-1}$ with $h(K,u)=\max_{x\in K}\langle x,u\rangle$: the signed distance from the origin to the hyperplane that supports $K$ with outward normal vector $u$. For $x\in\partial K$ let $u_x$ be the outer unit normal to $K$ at $x$. The **surface area measure** $S(K,\cdot)$ is the Borel measure on $S^{n-1}$ for which $S(K,E)$ is the $(n-1)$-dimensional volume of the set of points $x\in\partial K$ with $u_x\in E$.

**Theorem.**

$$
\operatorname{vol}_n(K)=\frac1n\int_{S^{n-1}}h(K,u)\,dS(K,u)=\frac1n\int_{\partial K}\langle x,u_x\rangle\,dx,
$$

where $dx$ is the $(n-1)$-dimensional volume on $\partial K$.

## Depends on

- [Convex set](../../../convex-set.md).
- [Euclidean volume](../../symmetric-mahler-volume-bound/euclidean-volume.md), for $\operatorname{vol}_n$ and the $(n-1)$-dimensional volume of the boundary.

## Proof depends on

- [Minkowski mixed volumes and Steiner's formula](minkowski-mixed-volumes-and-steiner-formula.md), for the mixed volume $V_1(K,L)$ and its value $V_1(K,K)=\operatorname{vol}_n(K)$.

## Proof sketch

For convex bodies $K$ and $L$ the mixed volume $V_1(K,L)=V(K,\ldots,K,L)$ satisfies $nV_1(K,L)=\lim_{\varepsilon\to0^+}\bigl(\operatorname{vol}_n(K+\varepsilon L)-\operatorname{vol}_n(K)\bigr)/\varepsilon$ and has the integral representations $V_1(K,L)=\frac1n\int_{\partial K}h(L,u_x)\,dx=\frac1n\int_{S^{n-1}}h(L,u)\,dS(K,u)$. For $L=K$ the limit is the derivative of $(1+\varepsilon)^n\operatorname{vol}_n(K)$ at $\varepsilon=0$, so $V_1(K,K)=\operatorname{vol}_n(K)$, and $h(K,u_x)=\langle x,u_x\rangle$ because the supporting hyperplane with normal $u_x$ passes through $x$.

## Sources

- R. J. Gardner, [*The Brunn–Minkowski inequality*](https://doi.org/10.1090/S0273-0979-02-00941-2), *Bull. Amer. Math. Soc.* 39 (2002), 355–405: p. 355, "convex bodies (compact convex sets with nonempty interiors)"; §5, p. 364, equation (14), "$nV_1(K,L)=\lim_{\varepsilon\to0^+}\frac{V(K+\varepsilon L)-V(K)}{\varepsilon}$"; §6, p. 366, equations (18) and (19), "$V_1(K,L)=\frac1n\int_{\partial K}h_L(u_x)\,dx$, for convex bodies $K$ and $L$ in $\mathbb R^n$", where "$h_L(u)$ is the support function of the convex body $L$, the function on $S^{n-1}$ giving the signed distance from the origin to the hyperplane supporting $L$ with outward normal vector $u$" and "The vector $u_x$ is again the outer unit normal to $K$ at $x$", and "$V_1(K,L)=\frac1n\int_{S^{n-1}}h_L(u)\,dS(K,u)$", where on p. 367 "the measure $S(K,\cdot)$ is a finite Borel measure in $S^{n-1}$ called the surface area measure of $K$" and, for a Borel set $E\subseteq S^{n-1}$ "the $V_{n-1}$-measure of the set of points $x\in\partial K$ where the outer normal $u_x\in E$". The source does not state the case $L=K$ separately: it is the page's own consequence of (14), as sketched above. For the integral representations the source refers to R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993, Theorem 5.1.6, which was not consulted.
