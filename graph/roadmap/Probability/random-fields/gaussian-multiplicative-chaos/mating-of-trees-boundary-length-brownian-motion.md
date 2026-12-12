# Mating of trees: the boundary lengths of space-filling SLE on a $\gamma$-quantum cone form a correlated Brownian motion

When an independent whole-plane space-filling $\mathrm{SLE}_{16/\gamma^2}$ explores a $\gamma$-quantum cone ($\gamma \in (0, 2)$) parameterized by $\gamma$-LQG area, the net changes of the quantum lengths of its left and right outer boundaries evolve as a correlated planar Brownian motion with correlation $-\cos(\pi\gamma^2/4)$.

Fix $\gamma \in (0, 2)$ and set $\kappa' := 16/\gamma^2 \in (4, \infty)$. Let $\mathcal{C} = (\mathbb{C}, h, 0, \infty)$ be a [$\gamma$-quantum cone](quantum-wedge-and-quantum-cone.md), with its [$\gamma$-LQG area measure](liouville-quantum-gravity-coordinate-change.md) $\mu_h$. Let $\eta'$ be a [whole-plane space-filling $\mathrm{SLE}_{\kappa'}$](whole-plane-space-filling-sle.md) from $\infty$ to $\infty$, sampled independently of $\mathcal{C}$, with $\eta'(0) = 0$, and reparameterized by $\gamma$-LQG area, so that

$$
\mu_h\bigl(\eta'([s, t])\bigr) = t - s \qquad \text{for all } -\infty < s < t < \infty .
$$

For $t \in \mathbb{R}$, the left boundaries of $\eta'((-\infty, t])$ and of $\eta'((-\infty, 0])$ are flow lines of a common angle that merge. Write $\nu_h$ for quantum boundary length on the indicated sides of these cut surfaces, not a measure on a boundary of the cone itself. In a conformal chart $\psi:\mathbb H\to D$ of a cut component $D$, pull back the restricted field by the LQG coordinate change $h|_D\circ\psi+Q\log|\psi'|$, where $Q=2/\gamma+\gamma/2$. Measure the corresponding boundary arc in the half-plane chart by the semicircle boundary length measure. In a beaded surface this convention applies to the ordered bead arcs. Define $L_t$ as the length of the left boundary segment at time $t$, from $\eta'(t)$ to the merging point, minus the length of the left boundary segment at time $0$, from $\eta'(0)$ to that same point. Define $R_t$ in the same way using the right boundaries and their merging point.

1. **Brownian motion.** The process $(L_t, R_t)_{t \in \mathbb{R}}$ is a correlated two-sided two-dimensional Brownian motion with $L_0 = R_0 = 0$: the processes with indices $t \ge 0$ and $-t$ for $t \ge 0$ are independent planar Brownian motions with the same covariance. Up to a non-random linear reparameterization of time,

    $$
    \operatorname{var}(L_t) = \operatorname{var}(R_t) = |t|, \qquad \operatorname{cov}(L_t, R_t) = -\cos\Bigl(\frac{4\pi}{\kappa'}\Bigr)|t| = -\cos\Bigl(\frac{\pi\gamma^2}{4}\Bigr)|t| \qquad (t \in \mathbb{R}).
    $$

    In particular $L$ and $R$ are independent when $\gamma = \sqrt{2}$ ($\kappa' = 8$), positively correlated when $\gamma \in (\sqrt{2}, 2)$ ($\kappa' \in (4, 8)$) and negatively correlated when $\gamma \in (0, \sqrt{2})$ ($\kappa' > 8$).

2. **Stationarity.** The joint law of $(h, \eta')$ as a path-decorated quantum surface is invariant under shifting by $t$ units of $\gamma$-LQG area time and recentering: for each $t \in \mathbb{R}$,

    $$
    (h, \eta') \overset{d}{=} \bigl(h(\cdot + \eta'(t)),\ \eta'(\cdot + t) - \eta'(t)\bigr)
    $$

    as path-decorated quantum surfaces.

3. **Past and future.** The quantum surfaces parameterized by $\eta'([0, \infty))$ and by $\eta'((-\infty, 0])$ are independent quantum wedges, each of weight $2 - \frac{\gamma^2}{2}$ and with wedge angle parameter $\theta = \pi$. For $\gamma^2>2$ these are thin, beaded wedges; for $\gamma^2<2$ they are thick wedges of weight strictly above $\gamma^2/2$.

    When $\gamma=\sqrt 2$ (so $\kappa'=8$) each is the critical weight-one wedge, with $\alpha=Q$ and $W=\gamma^2/2$. In the strip $\mathcal S=\{z:0<\operatorname{Im}z<\pi\}$ marked at $-\infty,+\infty$, the field's component constant on vertical segments is $(2/\gamma)\log Z$, where $Z$ is a dimension-two Bessel process started at zero (the norm of a standard planar Brownian motion started at zero). Use the time change making the log component's quadratic variation $2\,dt$, up to translation of the strip coordinate, with the starting end at the first mark. The independent lateral component is the projection of the free-boundary strip GFF onto the orthogonal complement, for the Dirichlet inner product, of the functions constant on vertical segments, with zero average on $[0,i\pi]$. This is DMS's critical model (§4.4, p. 82, with the strip decomposition in Lemma 4.3, p. 74).

## Expansion

Break this theorem into pages for the steps of its proof:

1. **Boundary lengths in cut charts.** The quantum boundary measures of the flow-line arcs, including the ordered arcs of a beaded component, with the nonsmooth-boundary convention in DMS §1.1.1, p. 7 after (1.3), and §1.4.1, p. 26.
2. **Cutting and slicing a cone.** A quantum cone of weight $W > 0$ cut along an independent whole-plane $\mathrm{SLE}_{\gamma^2}(W - 2)$ process from $0$ is a quantum wedge of weight $W$, and the cone and the curve are recovered by welding its two sides according to boundary length. For cone slicing with $W\ge\gamma^2/2$, use the flow lines from $0$ of an independent auxiliary whole-plane GFF minus $\frac{W+\gamma^2-4}{2\gamma}\arg(\cdot)$, with ordered angles in $[0,2\pi W/(4-\gamma^2))$. The independent wedges between successive rays have weights $(\theta_j-\theta_{j-1})\chi/\lambda$ with cyclic indexing, where $\chi=2/\gamma-\gamma/2$ and $\lambda=\pi/\gamma$ (Proposition 7.16). When the input cone's first cut gives a thin wedge ($W<\gamma^2/2$), use Proposition 7.15 and the beadwise conditional version of wedge slicing in the proof of Proposition 7.16, p. 137, as used in Lemma 8.2. This input-cone threshold is distinct from the threshold for the two resulting wedges in statement item 3.
3. **Stationarity**, item 2. Near a point sampled from the $\gamma$-LQG area measure the field looks like a GFF with a $-\gamma\log|\cdot|$ singularity, and zooming in on such a field gives a $\gamma$-quantum cone.
4. **Some Brownian motion.** For every $\kappa' > 4$, $(L, R)$ is the image of a pair of independent standard two-sided Brownian motions under a deterministic linear map. The proof uses items 2 and 3, the scale invariance of the cone, and the symmetry between left and right.
5. **The correlation for $\kappa' \in (4, 8)$.**
   - The local cut times of $\eta'$ in quantum-area time almost surely have Hausdorff dimension $1 - 2/\gamma^2$. The thin wedge's bead areas are encoded by excursions of a Bessel process of dimension $\delta=4/\gamma^2$, whose inverse local time at zero is a stable subordinator with range of dimension $1-\delta/2$.
   - Local cut times correspond to cone times of $(L, R)$, and Evans's formula for the Hausdorff dimension of the cone times of planar Brownian motion then identifies the linear map.
6. **The correlation for $\kappa' = 8$.** For a planar Brownian motion $(X,Y)$ with standard coordinates and strictly negative covariance at time $1$, almost surely only finitely many positive integers $k$ satisfy both $X_k-\inf_{s\in[0,k]}X_s\le1$ and $Y_k-\inf_{s\in[0,k]}Y_s\le1$ (Lemma 8.6). The complementary prerequisite is the weight-one wedge's strip description with vertical-average drift parameter zero, and the joint near-minimum behavior used in Lemma 8.7, p. 142.
7. **The correlation for $\kappa' > 8$.** Compute the tail exponent of an approximate cone-time event for $\mathrm{SLE}_{\kappa'}$ on a quantum wedge, from a Euclidean exponent and a quantum moment estimate, and match it with the corresponding exponent for Brownian motion.

## Depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](quantum-wedge-and-quantum-cone.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](liouville-quantum-gravity-coordinate-change.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)
- [Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$](whole-plane-space-filling-sle.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Planar Dirichlet inner product and Green's function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)
- [Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$](whole-plane-space-filling-sle.md)

The cone cutting and slicing input is Theorem 1.5 and Proposition 7.16, as used in the proof of Lemma 8.2.

## Sources

- B. Duplantier, J. Miller and S. Sheffield, *Liouville quantum gravity as a mating of trees*, Astérisque 427, Société Mathématique de France (2021), [doi:10.24033/ast.1149](https://doi.org/10.24033/ast.1149); read in arXiv:1409.7055v4:
  - §1.1.1, pp. 6–7, (1.1)–(1.3) for the area measure, boundary length in charts of cut surfaces, and coordinate change; §1.4.1, p. 26, for the signed boundary-segment differences defining $L_t$ and $R_t$;
  - Theorem 1.9, pp. 26–27, for the Brownian motion for every $\gamma \in (0, 2)$, the covariance formula for $\kappa' \in (4, 8]$, and items 2 and 3;
  - Remark 1.10, p. 28, which says that the covariance formula holds for every $\kappa' > 4$ and credits the case $\kappa' > 8$ to Gwynne, Holden, Miller and Sun;
  - §1.4.2, p. 30, and the remarks after Theorem 8.1, p. 138, for the sign of the correlation: positive for $\gamma \in (\sqrt{2}, 2)$, zero for $\gamma = \sqrt{2}$, and nonpositive for $\gamma \in (0, \sqrt{2}]$;
  - for the expansion: Theorem 1.5, p. 19; Proposition 4.13 (ii), p. 80; the critical strip model (Lemma 4.3, p. 74; p. 76 and §4.4, p. 82); Proposition 4.18, p. 83; Propositions 7.14–7.16 and the beadwise argument, pp. 135–137; and Lemmas 8.2–8.7, pp. 139–142 (the endpoint strip argument is Lemma 8.7, p. 142). Lemma 8.4 uses J. Bertoin, *Lévy processes*, Cambridge University Press (1996), Chapter III, Theorem 15; Lemma 8.5 uses S. N. Evans, *On the Hausdorff dimension of Brownian cone points*, Math. Proc. Cambridge Philos. Soc. 98 (1985), 343–353, [doi:10.1017/S0305004100063519](https://doi.org/10.1017/S0305004100063519).
- E. Gwynne, N. Holden, J. Miller and X. Sun, *Brownian motion correlation in the peanosphere for $\kappa > 8$*, Ann. Inst. Henri Poincaré Probab. Stat. 53 (2017), 1866–1889, [doi:10.1214/16-AIHP774](https://doi.org/10.1214/16-AIHP774); read in arXiv:1510.04687v2:
  - Theorem 1.1, p. 5, for the correlation $-\cos(4\pi/\kappa')$ when $\gamma \in (0, \sqrt{2})$;
  - for the expansion: Lemmas 1.8 and 1.9, pp. 8–9, and Proposition 2.1, p. 11.
- E. Gwynne, N. Holden and X. Sun, *Mating of trees for random planar maps and Liouville quantum gravity: a survey*, arXiv:1910.04713v2 (2023), Theorem 4.6, p. 36, and §4.2.2. The arXiv record lists it as to appear in *Panoramas et Synthèses*.
