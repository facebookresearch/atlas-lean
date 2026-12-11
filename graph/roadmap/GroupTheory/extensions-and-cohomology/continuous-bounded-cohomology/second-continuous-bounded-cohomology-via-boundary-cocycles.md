# Isometric realization of second continuous bounded cohomology on a G-boundary

For any lcsc group $G$, Bader-Furman $G$-boundary $B$, and separable coefficient $G$-module $V$, there are no nonzero $G$-invariant alternating $1$-cochains on $B^2$, so $H^2_{\mathrm{cb}}(G; V)$ identifies isometrically with $Z L^\infty_{\mathrm{w}^*,\mathrm{alt}}(B^3; V)^G$.

**Theorem (Burger–Monod, 2002; Kaimanovich, 2003).** Let $G$ be a locally compact second countable group, let $(B, \nu)$ be a Bader–Furman $G$-boundary (so $B$ is Zimmer-amenable and $B \times B$ is isometrically ergodic), and let $V$ be a separable coefficient $G$-module (in particular, $V = \mathbb{R}$ with the trivial action or a separable Hilbert space with a continuous unitary $G$-representation). Then every $G$-equivariant alternating weak-$*$ bounded $1$-cochain on $B^2$ vanishes almost everywhere:

$$
L^\infty_{\mathrm{w}^*,\mathrm{alt}}(B^2; V)^G = 0.
$$

Consequently, the second continuous bounded cohomology is canonically isometrically isomorphic to the Banach space of $G$-invariant alternating bounded $2$-cocycles on $B^3$:

$$
H^2_{\mathrm{cb}}(G; V) \cong Z L^\infty_{\mathrm{w}^*,\mathrm{alt}}(B^3; V)^G.
$$

**Proof outline.** Because $V$ is a separable coefficient $G$-module, its $G$-action is continuous and isometric on the separable metric space $V$ (Monod 2010, Lemma 3.1(ii)), and every weak-$*$ measurable map into separable $V$ is Borel measurable by Pettis's measurability theorem. By isometric ergodicity of $B \times B$, every $f \in L^\infty_{\mathrm{w}^*,\mathrm{alt}}(B^2; V)^G$ is essentially constant, taking some fixed value $v_0 \in V^G$ almost everywhere. Alternation $f(b_2, b_1) = -f(b_1, b_2)$ then yields $v_0 = -v_0$, hence $v_0 = 0$ and $L^\infty_{\mathrm{w}^*,\mathrm{alt}}(B^2; V)^G = 0$. Substituting this into the Burger–Monod alternating amenable-space resolution theorem removes all $2$-coboundaries, giving the isometric identification of $H^2_{\mathrm{cb}}(G; V)$ with $Z L^\infty_{\mathrm{w}^*,\mathrm{alt}}(B^3; V)^G$.

## Depends on

- [Continuous bounded cohomology of a locally compact group](continuous-bounded-cohomology-of-locally-compact-groups.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)

## Proof depends on

- [Burger-Monod computation of continuous bounded cohomology via amenable spaces](burger-monod-amenable-space-resolution-theorem.md)
- [Isometric ergodicity, Bader-Furman boundary pairs, and strong boundaries](double-ergodicity-and-strong-boundaries.md)

## Sources

- Marc Burger and Nicolas Monod, *Continuous bounded cohomology and applications to rigidity theory*, Geom. Funct. Anal. 12 (2002), 219–280, [DOI 10.1007/s00039-002-8245-9](https://doi.org/10.1007/s00039-002-8245-9).
- Vadim A. Kaimanovich, *Double ergodicity of the Poisson boundary and applications to bounded cohomology*, Geom. Funct. Anal. 13 (2003), 852–861, [DOI 10.1007/s00039-003-0433-8](https://doi.org/10.1007/s00039-003-0433-8).
- Nicolas Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic groups and products*, J. Reine Angew. Math. 640 (2010), 167–202, [DOI 10.1515/CRELLE.2010.024](https://doi.org/10.1515/CRELLE.2010.024); [arXiv:0710.5361v1](https://arxiv.org/abs/0710.5361v1), Section 3.A, Lemma 3.1(ii).
- Uri Bader and Alex Furman, *Boundaries, rigidity of representations, and Lyapunov exponents*, Proceedings of the ICM 2014 Seoul, Vol. III, 71–96, [arXiv:1404.5107v1](https://arxiv.org/abs/1404.5107v1), Section 2, Remarks 2.4(1).
