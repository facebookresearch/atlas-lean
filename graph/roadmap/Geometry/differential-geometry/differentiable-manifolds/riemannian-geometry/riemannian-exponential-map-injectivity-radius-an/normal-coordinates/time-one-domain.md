# The exponential on its time-one domain

Let $p$ be a point of a Riemannian manifold $(M,g)$ with its Levi–Civita connection. Write $\gamma_v:J_v\to M$ for the maximal geodesic with $\gamma_v(0)=p$ and $\dot\gamma_v(0)=v\in T_pM$. Its time-one endpoint defines the exponential map

$$E_p:D_p\longrightarrow M,\qquad D_p=\{v:1\in J_v\},\qquad E_p(v)=\gamma_v(1).$$

The domain $D_p$ is an open subset of $T_pM$, star-shaped about zero: if $v\in D_p$, then $tv\in D_p$ for $0\le t\le1$. Whenever $tv\in D_p$, one has $E_p(tv)=\gamma_v(t)$, so $t\mapsto E_p(tv)$ is the geodesic $\gamma_v$.

## Depends on

- [Maximal geodesics and smooth dependence on initial data](../../geodesic-flow/maximal-geodesic-from-initial-data.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Definitions 16.5 and 16.6 and the rescaling identity $\exp_p(tv)=\gamma_{tv}(1)=\gamma_v(t)$ for $tv\in D(p)$ that follows Definition 16.6 (pp. 445–447).
