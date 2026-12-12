# Bondi–Metzner–Sachs asymptotic symmetry group

The asymptotic symmetries of an asymptotically flat spacetime at future null infinity do not reduce to the Poincaré group: they form the infinite-dimensional Bondi–Metzner–Sachs (BMS) group, a semidirect product of the abelian group of supertranslations with the Lorentz group. The ordinary translations survive as its unique four-dimensional normal subgroup, which is what makes the Bondi four-momentum well defined.

Setting: Use the Bondi–Sachs coordinates $(u, r, x^A)$ and fall-off conditions of the Bondi–Sachs mass-loss formula, with $(S^2, q_{AB})$ the unit round sphere and $D_A$ its Levi-Civita connection; future null infinity is $\mathcal{I}^+ \cong \mathbb{R} \times S^2$ with coordinates $(u, x^A)$. An asymptotic symmetry is a diffeomorphism defined near $\mathcal{I}^+$ that preserves the orientation of the sphere of generators, the Bondi gauge conditions $g_{rr} = 0$, $g_{rA} = 0$, $\partial_r \det(g_{AB}/r^2) = 0$ and the fall-off conditions; two asymptotic symmetries are identified when they induce the same map of $\mathcal{I}^+$. Let $\mathrm{SO}^+(3,1) \cong \mathrm{PSL}(2,\mathbb{C})$ act on $S^2 \cong \mathbb{CP}^1$ by Möbius transformations $\varphi_\Lambda$, and define the conformal factor $K_\Lambda > 0$ by $\varphi_\Lambda^* q = K_\Lambda^2 q$.

**Theorem (Bondi–van der Burg–Metzner 1962; Sachs 1962).** The asymptotic symmetries are described as follows.

1. Infinitesimally, modulo vector fields vanishing on $\mathcal{I}^+$, the generators of asymptotic symmetries form a Lie algebra isomorphic to $C^\infty(S^2) \rtimes \mathfrak{so}(3,1)$, consisting of the vector fields $\xi$ with components $\xi^A = Y^A + O(r^{-1})$, $\xi^r = -\frac{r}{2} D_A Y^A + O(1)$ and $\xi^u = f$, where $Y^A$ is a conformal Killing vector field of $(S^2, q_{AB})$, $\alpha \in C^\infty(S^2)$ is arbitrary, and

    $$f = \alpha + \frac{u}{2} D_A Y^A.$$

2. The induced action on $\mathcal{I}^+$ is the group of maps $(u, x) \mapsto \left(K_\Lambda(x)\left(u + \alpha(x)\right), \varphi_\Lambda(x)\right)$ with $\alpha \in C^\infty(S^2)$ and $\Lambda \in \mathrm{SO}^+(3,1)$. This group is the semidirect product $C^\infty(S^2) \rtimes \mathrm{SO}^+(3,1)$, in which $\Lambda$ acts on supertranslations by $(\Lambda \cdot \alpha)(x) = K_\Lambda(\varphi_\Lambda^{-1}(x))\, \alpha(\varphi_\Lambda^{-1}(x))$.
3. The supertranslations $(u, x) \mapsto (u + \alpha(x), x)$ form an abelian normal subgroup with quotient $\mathrm{SO}^+(3,1)$, and the translations, those $\alpha$ in the span of the spherical harmonics with $\ell \le 1$, form the unique four-dimensional normal subgroup of the BMS group.

## Depends on

- [Bondi–Sachs mass-loss formula](../relativistic-fields-and-black-hole-mechanics/bondi-sachs-mass-loss-formula.md)
- [Compactified Minkowski space](../conformal-infinity-and-cosmology/compactified-minkowski-space.md)
- [Celestial sphere and Möbius transformations](../lorentz-spinors-and-celestial-sphere/celestial-sphere-mobius.md)
- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)

## Proof depends on

- [Celestial sphere and Möbius transformations](../lorentz-spinors-and-celestial-sphere/celestial-sphere-mobius.md)

## Expansion

1. Define the Bondi gauge and the fall-off class as conditions on the metric components, and define asymptotic symmetries and their infinitesimal generators.
2. Write the asymptotic Killing equations $\mathcal{L}_\xi g_{rr} = 0$, $\mathcal{L}_\xi g_{rA} = 0$, $g^{AB} \mathcal{L}_\xi g_{AB} = 0$ and the fall-off preservation conditions; integrate them in $r$ to obtain the stated form of $\xi$.
3. Show that preservation of $h_{AB} = q_{AB} + O(r^{-1})$ forces $Y^A$ to be a conformal Killing vector of the round sphere and fixes the $u$-dependence of $f$.
4. Identify the conformal Killing vectors of $S^2$ with $\mathfrak{sl}(2,\mathbb{C}) \cong \mathfrak{so}(3,1)$ and integrate them to Möbius transformations, with their conformal factors $K_\Lambda$.
5. Compute the composition law of the maps of $\mathcal{I}^+$ and verify the semidirect product structure and the stated action on supertranslations.
6. Show that the $\ell \le 1$ subspace of $C^\infty(S^2)$ is invariant under the action, giving a normal subgroup isomorphic to $\mathbb{R}^4$ on which $\mathrm{SO}^+(3,1)$ acts by the vector representation.
7. Prove uniqueness of this four-dimensional normal subgroup by analysing the finite-dimensional invariant subspaces of the Lorentz action on functions of conformal weight one on the sphere.

## Sources

- H. Bondi, M. G. J. van der Burg, A. W. K. Metzner, *Gravitational waves in general relativity. VII. Waves from axi-symmetric isolated systems*, Proceedings of the Royal Society of London A **269** (1336), 21–52 (1962). doi:10.1098/rspa.1962.0161. Coordinate transformations preserving the Bondi form, including supertranslations.
- R. K. Sachs, *Asymptotic symmetries in gravitational theory*, Physical Review **128** (6), 2851–2864 (1962). doi:10.1103/PhysRev.128.2851. Determination of the full asymptotic symmetry group, its semidirect product structure, and the uniqueness of the translation subgroup as a four-dimensional normal subgroup.
- R. K. Sachs, *Gravitational waves in general relativity. VIII. Waves in asymptotically flat space-time*, Proceedings of the Royal Society of London A **270** (1340), 103–126 (1962). doi:10.1098/rspa.1962.0206. Asymptotic symmetry transformations in the general non-axisymmetric setting.
