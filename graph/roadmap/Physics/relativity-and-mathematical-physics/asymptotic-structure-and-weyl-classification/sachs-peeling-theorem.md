# Sachs peeling theorem

Along an outgoing light ray in a vacuum spacetime with a smooth conformal completion at future null infinity, the Weyl curvature decays in powers of the affine distance $r$. In the first four orders, each nonzero coefficient has the ray as a principal null direction of multiplicity at least $4$, $3$, $2$ and $1$, respectively. The leading $1/r$ coefficient, if nonzero, is type N; the fourth may be type I.

Setting: Let $(M, g)$ be a four-dimensional vacuum spacetime ($R_{ab} = 0$) that is asymptotically flat at future null infinity in Penrose's conformal sense: there are a manifold with boundary $\tilde M = M \cup \mathcal{I}^+$ and a smooth function $\Omega$ on $\tilde M$ with $\Omega > 0$ on $M$, $\Omega = 0$ and $d\Omega \ne 0$ on $\mathcal{I}^+$, such that $\tilde g = \Omega^2 g$ extends smoothly to $\tilde M$, and $\mathcal{I}^+$ is diffeomorphic to $\mathbb{R} \times S^2$ with the null generators of $\mathcal{I}^+$ as the $\mathbb{R}$-fibres (as holds for Penrose's asymptotically simple spacetimes). Let $\gamma$ be a future-directed null geodesic of $g$ with future endpoint on $\mathcal{I}^+$, let $r$ be an affine parameter along it, and let $(l^a, n^a, m^a, \bar m^a)$ be a null tetrad parallelly propagated along $\gamma$ with $l^a = \dot\gamma^a$, $l_a n^a = -1$ and $m_a \bar m^a = 1$. With the Weyl tensor $C_{abcd}$, define (in one standard sign convention) the Weyl scalars

$$\Psi_0 = C_{abcd} l^a m^b l^c m^d, \quad \Psi_1 = C_{abcd} l^a n^b l^c m^d, \quad \Psi_2 = C_{abcd} l^a m^b \bar m^c n^d, \quad \Psi_3 = C_{abcd} l^a n^b \bar m^c n^d, \quad \Psi_4 = C_{abcd} n^a \bar m^b n^c \bar m^d.$$

**Theorem (Sachs 1961, 1962; Penrose 1965).** Along $\gamma$, as $r \to \infty$,

$$\Psi_k = O(r^{k-5}), \qquad k = 0, 1, 2, 3, 4.$$

More precisely, the rescaled curvature $\Omega^{-1} \tilde C_{abcd}$ extends smoothly to $\mathcal{I}^+$, and in the parallelly propagated frame the Weyl tensor has the expansion

$$C_{abcd} = \frac{\mathrm{N}_{abcd}}{r} + \frac{\mathrm{III}_{abcd}}{r^2} + \frac{\mathrm{II}_{abcd}}{r^3} + \frac{\mathrm{I}_{abcd}}{r^4} + O(r^{-5}),$$

where the tensors $\mathrm{N}_{abcd}$, $\mathrm{III}_{abcd}$, $\mathrm{II}_{abcd}$ and $\mathrm{I}_{abcd}$ have frame components independent of $r$. Any of them may vanish; whenever nonzero, they have $l^a$ as a principal null direction of multiplicity at least $4$, $3$, $2$ and $1$ respectively, so they are then of Petrov types N, at most III, at most II and at most I.

## Depends on

- [Petrov classification of the Weyl tensor](petrov-classification-of-weyl-tensor.md)
- [Compactified Minkowski space](../conformal-infinity-and-cosmology/compactified-minkowski-space.md)
- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Ricci tensor](../lorentzian-geometry-and-causal-structure/ricci.md)

## Proof depends on

- [Petrov classification of the Weyl tensor](petrov-classification-of-weyl-tensor.md)
- [Differential Bianchi identity for Lorentzian curvature](../../physical-cosmology/general-relativity-foundations/differential-bianchi-identity.md)

## Expansion

1. Define asymptotic simplicity at $\mathcal{I}^+$, the conformal factor $\Omega$, and the unphysical metric $\tilde g = \Omega^2 g$.
2. Prove conformal invariance of the Weyl tensor, $\tilde C^a{}_{bcd} = C^a{}_{bcd}$, and that in vacuum the full Bianchi identity gives $\nabla^a C_{abcd} = 0$.
3. Show that $K_{abcd} = \Omega^{-1} \tilde C_{abcd}$ satisfies a conformally invariant equation $\tilde\nabla^a K_{abcd} = 0$ and that $\tilde C_{abcd}$ vanishes on $\mathcal{I}^+$, so that $K_{abcd}$ extends smoothly to $\mathcal{I}^+$.
4. Relate the affine parameter $r$ of $g$ along $\gamma$ to an affine parameter of $\tilde g$ and show that $\Omega$ is comparable to $1/r$ along $\gamma$: $r\,\Omega$ has a positive finite limit, whose value depends on the choice of $\Omega$.
5. Relate the physical parallel tetrad to a rescaled tetrad regular at $\mathcal{I}^+$: $l^a$, $m^a$ and $n^a$ scale with different powers of $\Omega$.
6. Transfer the boundedness of the components of $K_{abcd}$ to the decay $\Psi_k = O(r^{k-5})$ of the physical Weyl scalars.
7. Use the Petrov classification, in which the multiplicity of $l^a$ as a principal null direction is characterized by the vanishing of the leading Weyl scalars $\Psi_0, \dots, \Psi_j$, to identify the algebraic type of each coefficient.

## Sources

- R. K. Sachs, *Gravitational waves in general relativity. VI. The outgoing radiation condition*, Proceedings of the Royal Society of London A **264**, 309–338 (1961). doi:10.1098/rspa.1961.0202. Formulation of the outgoing radiation condition and the peeling behaviour of the Riemann tensor along outgoing rays.
- R. K. Sachs, *Gravitational waves in general relativity. VIII. Waves in asymptotically flat space-time*, Proceedings of the Royal Society of London A **270** (1340), 103–126 (1962). doi:10.1098/rspa.1962.0206. Peeling in the Bondi–Sachs framework for asymptotically flat vacuum spacetimes.
- R. Penrose, *Zero rest-mass fields including gravitation: asymptotic behaviour*, Proceedings of the Royal Society of London A **284** (1397), 159–203 (1965). Part II: derivation of the peeling property from continuity of the rescaled Weyl tensor at conformal infinity.
- E. T. Newman, R. Penrose, *An approach to gravitational radiation by a method of spin coefficients*, Journal of Mathematical Physics **3** (3), 566–578 (1962). doi:10.1063/1.1724257. Null-tetrad formalism and Weyl scalars used in the statement.
