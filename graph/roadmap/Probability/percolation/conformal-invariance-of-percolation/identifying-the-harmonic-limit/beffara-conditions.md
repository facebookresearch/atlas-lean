# Contour and boundary conditions for Beffara's triple

Let $D\subset\mathbb C$ be a bounded simply connected domain with Jordan boundary. Put $\tau=e^{2\pi i/3}$ and mark three distinct points $a_1,a_\tau,a_{\tau^2}$ in counterclockwise order on $\partial D$. For $\beta\in\{1,\tau,\tau^2\}$, let $J_\beta$ be the closed counterclockwise boundary arc from $a_{\tau\beta}$ to $a_{\tau^2\beta}$. Thus the index names the mark opposite the arc.

The conditions on a triple of continuous functions $f_\beta:\overline D\to\mathbb R$ are the following, for each $\beta$:

1. For every counterclockwise triangular contour $\Gamma$ in $D$ (the three straight sides of an interior triangle),

    $$
    \int_\Gamma f_{\tau\beta}(z)\,dz=\tau\int_\Gamma f_\beta(z)\,dz.
    $$

2. For every $z\in J_\beta$,

    $$
    f_\beta(z)=0,\qquad f_{\tau\beta}(z)+f_{\tau^2\beta}(z)=1.
    $$

## Depends on

- [Plane domain](../../../../Analysis/complex-analysis/geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Jordan curves in the plane](../../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Complex integral along a piecewise smooth path](../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md)

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://arxiv.org/pdf/0911.0063v2#page=24), *Probability Surveys* 8 (2011), §3.1, Definition 3.1, p. 170, and §3.4, Lemma 3.11(i)–(ii), p. 178. In Sun's arc notation take $(P_1,P_2,P_3)=(a_\tau,a_{\tau^2},a_1)$, so $(A_1,A_2,A_3)=(J_1,J_\tau,J_{\tau^2})$.
