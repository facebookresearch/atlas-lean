# Duplantier–Miller–Sheffield mating-of-trees (peanosphere) theorem

When an independent whole-plane space-filling $\mathrm{SLE}_{16/\gamma^2}$ explores a $\gamma$-quantum cone ($\gamma \in (0, 2)$) parameterized by $\gamma$-LQG area, the net left and right quantum boundary-length changes evolve as a correlated planar Brownian motion with correlation $-\cos(\pi\gamma^2/4)$ that almost surely determines the curve-decorated surface.

Fix $\gamma \in (0, 2)$ and set $\kappa' := 16/\gamma^2 \in (4, \infty)$. Let $(\mathbb{C}, h, 0, \infty)$ be a $\gamma$-quantum cone (an $\alpha$-quantum cone with $\alpha = \gamma$) equipped with its $\gamma$-LQG area measure $\mu_h^\gamma$ and boundary length measure $\nu_h^\gamma$. Let $\eta' : \mathbb{R} \to \mathbb{C}$ be an independent whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$ with $\eta'(0) = 0$, parameterized by $\gamma$-LQG area so that

$$
\mu_h^\gamma\bigl(\eta'([s, t])\bigr) = t - s \qquad \text{for all } -\infty < s < t < \infty.
$$

For each $t \in \mathbb{R}$, let $L_t$ (respectively $R_t$) denote the net change in the $\gamma$-LQG boundary length $\nu_h^\gamma$ of the left (respectively right) outer boundary of $\eta'((-\infty, t])$ relative to $t = 0$ (measuring length newly exposed minus length covered between $0$ and $t$).

1. **Correlated planar Brownian motion law:** There exists a deterministic constant $\mathfrak{a} = \mathfrak{a}(\gamma) > 0$ such that the two-sided process $(L_t, R_t)_{t \in \mathbb{R}}$ is a correlated two-dimensional Brownian motion with $L_0 = R_0 = 0$ and covariance

$$
\operatorname{Var}(L_t) = \operatorname{Var}(R_t) = \mathfrak{a}^2 |t|, \qquad \operatorname{Cov}(L_t, R_t) = -\mathfrak{a}^2 \cos\!\left(\frac{\pi \gamma^2}{4}\right) |t| \qquad (t \in \mathbb{R}).
$$

In particular, the coordinates $L$ and $R$ are independent at $\gamma = \sqrt{2}$ ($\kappa' = 8$), positively correlated for $\gamma \in (\sqrt{2}, 2)$ ($\kappa' \in (4, 8)$), and negatively correlated for $\gamma \in (0, \sqrt{2})$ ($\kappa' > 8$). The correlation formula is established for $\kappa' \in (4, 8]$ ($\gamma \in [\sqrt{2}, 2)$) by Duplantier–Miller–Sheffield and extended to $\kappa' > 8$ ($\gamma \in (0, \sqrt{2})$) by Gwynne–Holden–Miller–Sun.

2. **Measurability (mating of trees):** Almost surely, the two-sided Brownian path $(L_t, R_t)_{t \in \mathbb{R}}$ determines the pair $(h, \eta')$ uniquely up to a rigid rotation of $\mathbb{C}$ fixing $0$, identifying the curve-decorated $\gamma$-quantum cone with the topological mating of the pair of continuum random trees encoded by $L$ and $R$.

## Expansion

Break this mating-of-trees theorem into intermediate results:

1. **Space-filling $\mathrm{SLE}_{\kappa'}$ via imaginary geometry:** Construct whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ ($\kappa' > 4$) as the Peano curve between dual flow-line trees of an auxiliary whole-plane GFF of angle spacing $\pi/2$.
2. **Stationary and independent increments of $(L_t, R_t)$:** Apply Sheffield's quantum zipper conformal welding theorem at quantum-area stopping times to show that the future surface $\mathbb{C} \setminus \eta'((-\infty, t])$ is a wedge of fixed weight independent of the past, giving stationary independent continuous increments and hence a planar Brownian motion.
3. **Exact correlation $-\cos(\pi\gamma^2/4)$:** Compute the boundary-length tail exponent via KPZ scaling for $\kappa' \in (4, 8]$ (Duplantier–Miller–Sheffield) and via SLE–LQG cone-time exponents for $\kappa' > 8$ (Gwynne–Holden–Miller–Sun) to identify $\rho = -\cos(\pi\gamma^2/4)$ for all $\gamma \in (0, 2)$.
4. **Almost-sure measurability of $(h, \eta')$ from $(L, R)$:** Show that the peanosphere equivalence relation on $\mathbb{R}$ recovers the curve-decorated cone uniquely via conformal welding of the countably many quantum disks pinched off by $\eta'$.

## Depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)
- [Sheffield's conformal welding theorem and the quantum gravity zipper](sheffield-quantum-zipper-conformal-welding.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](../../percolation/schramm-loewner-evolution/sle-phase-transitions-at-four-and-eight.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](quantum-wedge-and-quantum-cone.md)
- [Liouville quantum gravity boundary length measure](lqg-boundary-length-measure.md)
- [Sheffield's conformal welding theorem and the quantum gravity zipper](sheffield-quantum-zipper-conformal-welding.md)
- [Duplantier–Sheffield KPZ scaling relation](kpz-scaling-relation.md)
- [Conditional GFF law along chordal SLE4](../../percolation/schramm-loewner-evolution/sle4-conditional-gff-coupling.md)
- [The Gaussian free field determines its SLE4 level line](../../percolation/schramm-loewner-evolution/sle4-level-line-determined-by-gff.md)

## Sources

- B. Duplantier, J. Miller, and S. Sheffield, *Liouville quantum gravity as a mating of trees*, Astérisque 427, Société Mathématique de France (2021), [SMF](https://doi.org/10.24033/ast.1149), Theorem 1.9 and Chapters 8–9.
- E. Gwynne, N. Holden, J. Miller, and X. Sun, *Brownian motion correlation in the peanosphere for $\kappa > 8$*, Ann. Inst. Henri Poincaré Probab. Stat. 53 (2017), 1866–1897, [Project Euclid](https://doi.org/10.1214/16-AIHP774), Theorem 1.1.
- E. Gwynne, N. Holden, and X. Sun, *Mating of trees for random planar maps and Liouville quantum gravity: a survey*, in *Universality and Scaling Limits in Probability Theory and Statistical Mechanics*, Springer Proceedings in Mathematics & Statistics 415, Springer (2023), [Springer](https://doi.org/10.1007/978-3-031-20863-8_3), Section 3.
