# Bondi–Sachs mass-loss theorem

The Bondi mass of an isolated gravitating system, measured on cuts of future null infinity, can only decrease along retarded time, and its rate of decrease is the flux of gravitational radiation encoded in the news tensor. This is the precise sense in which gravitational waves carry positive energy away from an isolated source.

Setting: Geometrized units $G = c = 1$. Let $(\mathcal{M}, g)$ be a four-dimensional vacuum spacetime ($R_{ab} = 0$) that near future null infinity admits Bondi–Sachs coordinates $(u, r, x^A)$: $u$ is a retarded time whose level sets are outgoing null hypersurfaces, $r$ is the areal radius along their generators, and $x^A$ are coordinates on the unit two-sphere with round metric $q_{AB}$, Levi-Civita connection $D_A$ and area element $d\Omega$. The metric has the form

$$ds^2 = -\frac{V}{r} e^{2\beta} du^2 - 2 e^{2\beta} du\, dr + r^2 h_{AB}\left(dx^A - U^A du\right)\left(dx^B - U^B du\right), \qquad \det h_{AB} = \det q_{AB},$$

and satisfies the Bondi fall-off conditions as $r \to \infty$ at fixed $(u, x^A)$:

$$h_{AB} = q_{AB} + \frac{C_{AB}}{r} + O(r^{-2}), \qquad \beta = O(r^{-2}), \qquad U^A = O(r^{-2}), \qquad \frac{V}{r} = 1 - \frac{2M}{r} + O(r^{-2}).$$

Here $C_{AB}(u, x^C)$ is the trace-free shear, $N_{AB} = \partial_u C_{AB}$ is the Bondi news tensor, $M(u, x^A)$ is the mass aspect, and indices are raised with $q^{AB}$. The Bondi mass of the cut $\{u\} \times S^2$ of future null infinity is

$$m_B(u) = \frac{1}{4\pi} \oint_{S^2} M(u, x^A)\, d\Omega.$$

**Theorem (Bondi–van der Burg–Metzner 1962; Sachs 1962).** Under these hypotheses the vacuum Einstein equations imply the mass-aspect evolution law

$$\partial_u M = -\frac{1}{8} N_{AB} N^{AB} + \frac{1}{4} D_A D_B N^{AB},$$

and consequently

$$\frac{d m_B}{d u} = -\frac{1}{32\pi} \oint_{S^2} N_{AB} N^{AB}\, d\Omega \le 0.$$

The Bondi mass is constant on an interval of retarded time if and only if the news tensor vanishes identically on that interval.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci tensor](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Compactified Minkowski space](../conformal-infinity-and-cosmology/compactified-minkowski-space.md)
- [Plane gravitational waves in linearized gravity](../../physical-cosmology/plane-gravitational-waves-in-linearized-gravity.md)

## Proof depends on

- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Contracted Bianchi identity and conservation](../../physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

1. Define Bondi–Sachs coordinates: a null function $u$, the areal coordinate $r$ fixed by $\det h_{AB} = \det q_{AB}$, and angular coordinates constant along the null generators; derive the stated metric form from $g^{uu} = 0$ and $g^{uA} = 0$.
2. Define the class of metrics with the Bondi fall-off conditions and the asymptotic quantities $C_{AB}$, $N_{AB}$ and $M$.
3. Split the vacuum equations into the hypersurface equations ($R_{rr} = 0$, $R_{rA} = 0$ and the trace of $R_{AB} = 0$), the evolution equation (trace-free part of $R_{AB} = 0$) and the supplementary equations ($R_{uu} = 0$, $R_{uA} = 0$).
4. Prove Bondi's lemma: by the contracted Bianchi identity, if the hypersurface and evolution equations hold, the supplementary equations hold everywhere once they hold at one value of $r$, hence they reduce to conditions on the coefficients of their leading powers of $1/r$.
5. Solve the hypersurface equations order by order in $1/r$, obtaining $\beta = -C_{AB} C^{AB}/(32 r^2) + O(r^{-3})$ and the leading term of $U^A$ in terms of $D_B C^{AB}$.
6. Extract the coefficient of $r^{-2}$ in $R_{uu} = 0$ to obtain the evolution law for $M$.
7. Integrate over $S^2$; the divergence term $D_A D_B N^{AB}$ integrates to zero by the divergence theorem on the sphere.
8. Use that $N_{AB} N^{AB} \ge 0$, with equality only for $N_{AB} = 0$, since $q_{AB}$ is Riemannian, to conclude monotonicity and the equality case.

## Sources

- H. Bondi, M. G. J. van der Burg, A. W. K. Metzner, *Gravitational waves in general relativity. VII. Waves from axi-symmetric isolated systems*, Proceedings of the Royal Society of London A **269** (1336), 21–52 (1962). doi:10.1098/rspa.1962.0161. Mass-loss formula for axisymmetric, reflection-symmetric isolated systems and the definition of news.
- R. K. Sachs, *Gravitational waves in general relativity. VIII. Waves in asymptotically flat space-time*, Proceedings of the Royal Society of London A **270** (1340), 103–126 (1962). doi:10.1098/rspa.1962.0206. Extension of the Bondi coordinates, field equations and mass-loss formula to general asymptotically flat spacetimes without symmetry.
- R. M. Wald, *General Relativity*, University of Chicago Press (1984). ISBN 0-226-87032-4. Chapter 11 (asymptotic flatness, Bondi energy and its flux at null infinity).
