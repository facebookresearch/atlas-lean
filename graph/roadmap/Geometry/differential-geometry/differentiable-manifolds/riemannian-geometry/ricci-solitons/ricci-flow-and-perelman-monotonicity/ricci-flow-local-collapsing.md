# Local collapsing of a Ricci flow

Let $M$ be a nonempty closed $n$-dimensional manifold, $n\ge 2$, and let $g(t)$ be a smooth solution of Hamilton's Ricci flow on $[0,T)$, where $0<T\le\infty$. Write $\operatorname{Rm}(g(t))$ for its [Riemann curvature tensor](../../curvature-of-riemannian-manifolds/riemann-curvature.md). For $p\in M$ and $r>0$, let

$$
B_{g(t)}(p,r)=\{x\in M:d_{g(t)}(x,p)<r\},
$$

where $d_{g(t)}$ is Riemannian distance, and let $\operatorname{Vol}_{g(t)}$ be Riemannian volume.

The flow is locally collapsing at $T$ if there exist sequences indexed by positive integers $k$, with $t_k\in(0,T)$, $p_k\in M$, and $r_k>0$, such that $t_k\to T$,

$$
\sup_{k\ge1}\frac{r_k^2}{t_k}<\infty,
$$

$$
|\operatorname{Rm}(g(t_k))|_{g(t_k)}(x)\le r_k^{-2}
\quad\text{for every }x\in B_{g(t_k)}(p_k,r_k),
$$

and

$$
\lim_{k\to\infty}r_k^{-n}
\operatorname{Vol}_{g(t_k)}\!\left(B_{g(t_k)}(p_k,r_k)\right)=0.
$$

For $T=\infty$, the condition $t_k\to T$ means $t_k\to+\infty$.

## Depends on

- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §13, definition of local collapsing preceding Theorem 13.3.
