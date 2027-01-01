# Positivity of the Bondi mass

The Bondi mass of an isolated system, measured at a retarded time on future null infinity, is non-negative when matter satisfies the dominant energy condition and the cut at that time is reached by a complete, asymptotically null spacelike slice with a single asymptotic end and no interior boundary; more strongly, the Bondi energy-momentum four-vector is zero or future-directed causal. Together with the Bondi–Sachs mass-loss formula, this shows that an isolated system cannot radiate away more energy than it has.

Setting: Geometrized units $G = c = 1$. Let $(\mathcal{M}, g)$ be a four-dimensional time-oriented spacetime satisfying the Einstein equations $G_{ab} = 8\pi T_{ab}$, where $T_{ab}$ obeys the dominant energy condition, and assume $(\mathcal{M}, g)$ is asymptotically flat at future null infinity $\mathcal{I}^+$ in the Bondi–Sachs sense, with matter falling off fast enough that the Bondi expansion of the metric holds. For a retarded time $u$ let $M(u, x^A)$ be the mass aspect on the cut $S_u = \{u\} \times S^2$ of $\mathcal{I}^+$ and define the Bondi four-momentum

$$P^a(u) = \frac{1}{4\pi} \oint_{S^2} M(u, x^A)\, n^a(x^A)\, d\Omega, \qquad n^a = \left(1, \sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta\right),$$

so that $P^0(u) = m_B(u)$ is the Bondi mass. Let $\Sigma$ be a smooth spacelike hypersurface which is asymptotically null: its closure in a conformal compactification meets $\mathcal{I}^+$ transversally in the cut $S_u$. Assume $\Sigma$ is complete for its induced Riemannian metric, has this single asymptotic end, and has no interior boundary.

**Theorem (Ludvigsen–Vickers 1981; Schoen–Yau 1982; Horowitz–Perry 1982).** Under these hypotheses the Bondi four-momentum $P^a(u)$ is zero or a future-directed causal vector:

$$m_B(u) \ge \sqrt{\delta_{ij} P^i(u) P^j(u)} \ge 0.$$

In particular the Bondi mass is non-negative at every retarded time $u$ for which such a hypersurface $\Sigma$ exists.

## Depends on

- [Bondi–Sachs mass-loss formula](../relativistic-fields-and-black-hole-mechanics/bondi-sachs-mass-loss-formula.md)
- [Asymptotically flat initial data and ADM mass](../positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)

## Proof depends on

- [Witten's spinor proof of positive mass](../positive-mass-and-black-hole-stability/witten-spinor-proof-of-positive-mass.md)
- [Riemannian positive mass theorem](../positive-mass-and-black-hole-stability/riemannian-positive-mass-theorem.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Expansion

1. Define asymptotically null (hyperboloidal) spacelike hypersurfaces and the decay of their induced metric and second fundamental form towards a cut of $\mathcal{I}^+$.
2. Define the Bondi four-momentum as the pairing of the mass aspect with the $\ell \le 1$ spherical harmonics, and show that it transforms as a Lorentz vector under change of Bondi frame.
3. Define the Nester–Witten two-form $\omega(\lambda)$ of a spinor field $\lambda$ and prove that its integral over spheres in $\Sigma$ converging to $S_u$ equals $-P_a \ell^a$ (signature $(-,+,+,+)$), where $\ell^a$ is the future null vector determined by the asymptotic value of $\lambda$.
4. Prove existence of a solution of the Witten–Dirac equation on $\Sigma$ asymptotic to a prescribed constant spinor at $S_u$, by elliptic theory on a complete manifold with an asymptotically hyperboloidal end.
5. Prove the Weitzenböck–Lichnerowicz identity expressing $d\omega(\lambda)$ on a solution of the Witten–Dirac equation as a sum of a non-negative square of the spinor derivative and the matter term $8\pi T_{ab} n^a \ell_\lambda^b$, where $n^a$ is the unit normal of $\Sigma$ and $\ell_\lambda^a$ the future null vector built from $\lambda$; the matter term is non-negative by the dominant energy condition, and Stokes' theorem gives $-P_a \ell^a \ge 0$ for every future null $\ell^a$.
6. Conclude that $P^a$ is future causal. Alternative route (Schoen–Yau): use the Jang equation to deform the asymptotically null data into Riemannian data to which the Riemannian positive mass theorem applies.

## Sources

- M. Ludvigsen, J. A. G. Vickers, *The positivity of the Bondi mass*, Journal of Physics A: Mathematical and General **14** (10), L389–L391 (1981). doi:10.1088/0305-4470/14/10/002. Spinor proof that the Bondi energy-momentum is future causal.
- R. Schoen, S.-T. Yau, *Proof that the Bondi mass is positive*, Physical Review Letters **48** (6), 369–371 (1982). doi:10.1103/PhysRevLett.48.369. Proof by reduction to the Riemannian positive mass theorem.
- G. T. Horowitz, M. J. Perry, *Gravitational energy cannot become negative*, Physical Review Letters **48** (6), 371–374 (1982). doi:10.1103/PhysRevLett.48.371. Witten-type spinor proof on asymptotically null hypersurfaces.
- E. Witten, *A new proof of the positive energy theorem*, Communications in Mathematical Physics **80** (3), 381–402 (1981). doi:10.1007/BF01208277. The spinorial method adapted in the proofs above.
