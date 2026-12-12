# Kaluza–Klein reduction of five-dimensional gravity on a circle

A $U(1)$-invariant five-dimensional metric $g_{\mu\nu}dx^\mu dx^\nu+\phi^2(dy+A_\mu dx^\mu)^2$ on $M\times S^1$ has scalar curvature $R-\frac14\phi^2F_{\mu\nu}F^{\mu\nu}-\frac2\phi\Box_g\phi$, and its five-dimensional vacuum Einstein equations are equivalent to four-dimensional Einstein–Maxwell–dilaton equations for $(g,A,\phi)$.

**Setting and conventions.** Let $M$ be a smooth $4$-manifold with a [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md) $g$ of signature $(-,+,+,+)$, a smooth $1$-form $A=A_\mu dx^\mu$ and a smooth function $\phi>0$. Let $L>0$, let $S^1=\mathbb{R}/L\mathbb{Z}$ with coordinate $y$, and on $\hat M=M\times S^1$ put

$$
\hat g=g_{\mu\nu}(x)\,dx^\mu dx^\nu+\phi(x)^2\big(dy+A_\mu(x)\,dx^\mu\big)^2 ,
$$

that is, $\hat g_{\mu\nu}=g_{\mu\nu}+\phi^2A_\mu A_\nu$, $\hat g_{\mu y}=\phi^2A_\mu$, $\hat g_{yy}=\phi^2$. Then $\hat g$ is a Lorentzian metric of signature $(-,+,+,+,+)$, invariant under the translations $y\mapsto y+s$, with $\det\hat g=\phi^2\det g$; conversely every smooth Lorentzian metric on $\hat M$ that is invariant under these translations and has $\hat g_{yy}>0$ has this form for unique $(g,A,\phi)$. Indices $\mu,\nu$ run over $0,\dots,3$ and are raised with $g$. Curvature conventions are $R^\rho{}_{\sigma\mu\nu}=\partial_\mu\Gamma^\rho_{\nu\sigma}-\partial_\nu\Gamma^\rho_{\mu\sigma}+\Gamma^\rho_{\mu\lambda}\Gamma^\lambda_{\nu\sigma}-\Gamma^\rho_{\nu\lambda}\Gamma^\lambda_{\mu\sigma}$, $R_{\sigma\nu}=R^\rho{}_{\sigma\rho\nu}$ (the [Ricci curvature](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)) and $R=g^{\sigma\nu}R_{\sigma\nu}$, so that the round unit $2$-sphere has scalar curvature $2$; hatted quantities belong to $\hat g$. Further $F=dA$, $F_{\mu\nu}=\partial_\mu A_\nu-\partial_\nu A_\mu$, and

$$
\Box_g\phi=\nabla^\mu\nabla_\mu\phi=\frac{1}{\sqrt{-\det g}}\,\partial_\mu\big(\sqrt{-\det g}\,g^{\mu\nu}\partial_\nu\phi\big).
$$

**Theorem.**

1. **Scalar curvature.** On $\hat M$,

    $$
    \hat R=R-\frac14\,\phi^2F_{\mu\nu}F^{\mu\nu}-\frac{2}{\phi}\,\Box_g\phi ,\qquad \hat R_{yy}=-\phi\,\Box_g\phi+\frac14\,\phi^4F_{\mu\nu}F^{\mu\nu}.
    $$

2. **Gauge transformations are diffeomorphisms.** For a smooth $\lambda:M\to\mathbb{R}$, the diffeomorphism $(x,y)\mapsto(x,y+\lambda(x))$ of $\hat M$ pulls back the metric with data $(g,A,\phi)$ to the metric with data $(g,A+d\lambda,\phi)$; in particular $F$ is unchanged.
3. **Reduced Lagrangian.** With $L$ the circumference of the circle,

    $$
    \int_{S^1}\hat R\,\sqrt{-\det\hat g}\,dy=L\sqrt{-\det g}\,\Big(\phi R-\frac14\,\phi^3F_{\mu\nu}F^{\mu\nu}\Big)-2L\,\partial_\mu\big(\sqrt{-\det g}\,g^{\mu\nu}\partial_\nu\phi\big),
    $$

    so for variations of compact support the five-dimensional Einstein–Hilbert density of $U(1)$-invariant metrics and the density $L\sqrt{-\det g}\,(\phi R-\frac14\phi^3F_{\mu\nu}F^{\mu\nu})$ differ by a divergence.
4. **Field equations.** $\hat g$ satisfies the vacuum Einstein equations $\hat R_{AB}=0$ if and only if $(g,A,\phi)$ satisfy

    $$
    G_{\mu\nu}=\frac{\phi^2}{2}\,T_{\mu\nu}+\frac1\phi\big(\nabla_\mu\nabla_\nu\phi-g_{\mu\nu}\Box_g\phi\big),\qquad \nabla_\mu\big(\phi^3F^{\mu\nu}\big)=0,\qquad \Box_g\phi=\frac14\,\phi^3F_{\mu\nu}F^{\mu\nu},
    $$

    where $G_{\mu\nu}=R_{\mu\nu}-\frac12Rg_{\mu\nu}$ and $T_{\mu\nu}=F_{\mu\alpha}F_\nu{}^\alpha-\frac14g_{\mu\nu}F_{\alpha\beta}F^{\alpha\beta}$. These are the Euler–Lagrange equations of the reduced density in item 3 (with the dilaton equation $R=\frac34\phi^2F_{\mu\nu}F^{\mu\nu}$ replaced by its equivalent, given the trace $R=3\Box_g\phi/\phi$ of the first equation). In the subclass $\phi\equiv1$ the third equation forces $F_{\mu\nu}F^{\mu\nu}=0$, and the first two become the Einstein–Maxwell equations with that constraint.

The theorem is a statement about Lorentzian metrics on $M\times S^1$. It does not assert that spacetime has a fifth dimension.

## Depends on

- [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature of a spacetime](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)

## Proof depends on

- [Lorentzian metric](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature of a spacetime](../../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/ricci.md)

## Sources

- Th. Kaluza, "Zum Unitätsproblem der Physik", *Sitzungsberichte der Preussischen Akademie der Wissenschaften zu Berlin (Mathematisch-Physikalische Klasse)* 1921, 966–972.
- O. Klein, "Quantentheorie und fünfdimensionale Relativitätstheorie", *Zeitschrift für Physik* 37 (1926), 895–906. [doi:10.1007/BF01397481](https://doi.org/10.1007/BF01397481)
- J. M. Overduin and P. S. Wesson, "Kaluza–Klein gravity", *Physics Reports* 283 (1997), 303–378. [doi:10.1016/S0370-1573(96)00046-4](https://doi.org/10.1016/S0370-1573%2896%2900046-4)
- R. S. Palais, "The principle of symmetric criticality", *Communications in Mathematical Physics* 69 (1979), 19–30. [doi:10.1007/BF01941322](https://doi.org/10.1007/BF01941322)
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.4.
