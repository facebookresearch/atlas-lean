# Evolution equation for area-normalized mean curvature flow

Let $F_t:M\to\mathbb{R}^{n+1}$, $0\le t<T$ with $T>0$, be a smooth mean curvature flow of a nonempty compact connected $n$-manifold without boundary, $n\ge 2$. Use the convention $\partial_t F_t=-H\nu$, where $\nu$ is the chosen unit normal and $H$ is the trace in the induced metric of $A(X,Y)=\langle D_X\nu,dF_t(Y)\rangle$, with $D$ the Euclidean connection. Write $a(t)=\int_M d\mu_t$ for the area in the induced metric. Relative to a fixed origin define

$$\psi(t)=\left(\frac{a(0)}{a(t)}\right)^{1/n},\qquad s(t)=\int_0^t\psi(u)^2\,du,\qquad \widetilde F_{s(t)}=\psi(t)F_t.$$

For each $s$ in the range of $s(t)$, let $d\widetilde\mu_s$ and $\widetilde H$ be the induced area measure and mean curvature of $\widetilde F_s$, computed with the same convention, and let $\widetilde\nu$ be the corresponding unit normal. Set $b(s)=\bigl(\int_M\widetilde H^2\,d\widetilde\mu_s\bigr)/\bigl(\int_M d\widetilde\mu_s\bigr)$. The rescaled immersion obeys

$$\partial_s\widetilde F_s=-\widetilde H\widetilde\nu+\frac{b(s)}{n}\widetilde F_s.$$

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-equation.md)

## Proof depends on

- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)

## Sources

- G. Huisken, "Flow by mean curvature of convex surfaces into spheres", J. Differential Geom. 20 (1984), 237–266, doi:10.4310/jdg/1214438998, §9, derivation of equation (2), p. 260.
