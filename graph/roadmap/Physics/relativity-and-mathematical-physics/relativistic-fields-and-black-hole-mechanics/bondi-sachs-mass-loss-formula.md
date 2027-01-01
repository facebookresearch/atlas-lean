# Bondi–Sachs mass-loss formula

**Theorem (Wald, §11.2; Penrose, §19.8 (not read; unverified)).** For a vacuum spacetime in Bondi–Sachs coordinates near future null infinity $\mathscr{I}^+$, the Bondi mass of cuts $u = \text{const}$ satisfies $dM_B/du = -\frac{1}{32\pi}\oint N_{AB}N^{AB}\, d\Omega \le 0$, so gravitational radiation can only decrease mass.

Setting. Units $G = c = 1$, signature $(-, +, +, +)$. $(M, g)$ solves the vacuum Einstein equation $R_{ab} = 0$ ([Einstein field equation](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md) with $T = 0$, $\Lambda = 0$) in a region covered by **Bondi–Sachs coordinates** $(u, r, x^A)$, $A = 2, 3$, with $u$ a retarded time whose level sets are null hypersurfaces, $r$ an areal radius along their generators, $x^A$ coordinates on $S^2$, and

$$
g = -\frac{V}{r} e^{2\beta}\, du^2 - 2 e^{2\beta}\, du\, dr + r^2 h_{AB} (dx^A - U^A du)(dx^B - U^B du), \qquad \det h_{AB} = \det s_{AB},
$$

where $s_{AB}$ is the unit round metric on $S^2$, with $d\Omega$ its area element and $D_A$ its covariant derivative. Assume that the metric functions admit expansions in $1/r$ as $r \to \infty$ at fixed $(u, x^A)$, uniformly with their derivatives, of the form

$$
\beta = O(r^{-2}), \quad U^A = O(r^{-2}), \quad V = r - 2m(u, x^A) + O(r^{-1}), \quad h_{AB} = s_{AB} + \frac{C_{AB}(u, x^A)}{r} + O(r^{-2}),
$$

so that the conformal completion attaches future null infinity $\mathscr{I}^+ = \{r = \infty\}$, with cuts $u = \text{const}$. Here $C_{AB}$ is trace-free with respect to $s_{AB}$, the **news tensor** is $N_{AB} = \partial_u C_{AB}$, and $m$ is the **mass aspect**. The **Bondi mass** of the cut at retarded time $u$ is

$$
M_B(u) = \frac{1}{4\pi} \oint_{S^2} m(u, x^A)\, d\Omega .
$$

**Statement.** The vacuum Einstein equation implies $\partial_u m = -\tfrac18 N_{AB}N^{AB} + \tfrac14 D_A D_B N^{AB}$, with indices moved by $s_{AB}$, and therefore

$$
\frac{dM_B}{du} = -\frac{1}{32\pi} \oint_{S^2} N_{AB} N^{AB}\, d\Omega \le 0 ,
$$

with equality at $u$ exactly when the news vanishes on that cut. In Bondi's axisymmetric gauge, $C_{AB}\,dx^A dx^B = 2c\,(d\theta^2 - \sin^2\theta\, d\phi^2)$ and the formula reads $dM_B/du = -\frac{1}{4\pi}\oint (\partial_u c)^2\, d\Omega$, Bondi's original form.

Consequently, on any retarded-time interval of positive length, the Bondi mass is constant if and only if the news vanishes throughout the interval.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Compactified Minkowski space](../conformal-infinity-and-cosmology/compactified-minkowski-space.md)
- [Plane gravitational waves in linearized gravity](../../physical-cosmology/plane-gravitational-waves-in-linearized-gravity.md)
- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature of a spacetime](../lorentzian-geometry-and-causal-structure/ricci.md), for $R_{ab}$
- [Round Sphere Metric](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md), for $s_{AB}$
- [Riemannian volume](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md), for the area element $d\Omega$
- [Covariant derivative of a covariant tensor field](../../physical-cosmology/general-relativity-foundations/covariant-derivative-on-lower-indices.md), for $D_A$ on tensor fields

## Proof depends on

- [Einstein field equation with matter and cosmological constant](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [The Einstein tensor has zero divergence](../../physical-cosmology/general-relativity-foundations/divergence-of-the-einstein-tensor.md)

## Proof outline

1. Take $u$ with null level sets, $r$ fixed by $\det h_{AB} = \det s_{AB}$, and angular coordinates constant along the null generators; then $g^{uu} = 0$ and $g^{uA} = 0$ give the stated form of the metric.
2. Split the vacuum equations into the hypersurface equations ($R_{rr} = 0$, $R_{rA} = 0$ and the trace of $R_{AB} = 0$), the evolution equation (trace-free part of $R_{AB} = 0$) and the supplementary equations ($R_{uu} = 0$, $R_{uA} = 0$).
3. Prove Bondi's lemma: by the contracted Bianchi identity, if the hypersurface and evolution equations hold, the supplementary equations hold everywhere once they hold at one value of $r$, hence they reduce to conditions on the coefficients of their leading powers of $1/r$.
4. Differentiate the expansions term by term, which their assumed uniformity with the derivatives allows, and solve the hypersurface equations order by order in $1/r$, obtaining $\beta = -C_{AB} C^{AB}/(32 r^2) + O(r^{-3})$ and the leading term of $U^A$ in terms of $D_B C^{AB}$.
5. Extract the coefficient of $r^{-2}$ in $R_{uu} = 0$ to obtain the evolution law for $m$.
6. Integrate over $S^2$; the divergence term $D_A D_B N^{AB}$ integrates to zero by the divergence theorem on the sphere.
7. Use that $N_{AB} N^{AB} \ge 0$, with equality only for $N_{AB} = 0$, since $s_{AB}$ is Riemannian, to conclude monotonicity and the equality case.

## Expansion

This node is to be broken down. A good expansion adds pages for:

- asymptotically simple spacetimes and the conformal boundary $\mathscr{I}^+$;
- existence of Bondi–Sachs coordinates;
- the Ricci tensor of a Bondi–Sachs metric, with the hypersurface equations for $\beta$, $U^A$, $V$ and the evolution equation for $h_{AB}$ in vacuum;
- the supplementary conditions among the vacuum Einstein equations in these coordinates;
- the asymptotic solution of the hypersurface equations, yielding the expansions above;
- the mass-aspect evolution equation;
- the loss of Bondi energy–momentum, which extends the formula from the mass to the four-momentum;
- the flux formula with matter, which adds a term from $\lim r^2 T_{uu} \ge 0$;
- the gauge (BMS supertranslation) behavior of $C_{AB}$;
- the definition of the news as a gauge-invariant tensor on $\mathscr{I}^+$;
- positivity of $M_B$ together with the limit $u \to -\infty$ relating $M_B$ to the ADM mass of [asymptotically flat initial data](../positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md).

## Related topics

- [Komar mass, Komar angular momentum and the Smarr formula](komar-mass-and-angular-momentum.md), for the mass of a stationary asymptotically flat spacetime
- [Hawking's black-hole area theorem](hawking-black-hole-area-theorem.md), for future null infinity $\mathscr{I}^+$ in a conformal completion
- [Conformal diagram of Minkowski space](../conformal-infinity-and-cosmology/minkowski-conformal-diagram.md), for $\mathscr{I}^+$ in Minkowski space

## Sources

- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, §11.2 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §19.8 (not read; unverified).
- H. Bondi, M. G. J. van der Burg, A. W. K. Metzner, *Gravitational waves in general relativity. VII. Waves from axi-symmetric isolated systems*, Proceedings of the Royal Society of London A **269** (1336), 21–52 (1962). doi:10.1098/rspa.1962.0161. Mass-loss formula for axisymmetric, reflection-symmetric isolated systems and the definition of news.
- R. K. Sachs, *Gravitational waves in general relativity. VIII. Waves in asymptotically flat space-time*, Proceedings of the Royal Society of London A **270** (1340), 103–126 (1962). doi:10.1098/rspa.1962.0206. Extension of the Bondi coordinates, field equations and mass-loss formula to general asymptotically flat spacetimes without symmetry.
