# Mating of trees: space-filling SLE realizes the topological mating of the boundary-length trees

Let $\gamma \in (0, 2)$, $\kappa' = 16/\gamma^2$, the $\gamma$-quantum cone $\mathcal{C} = (\mathbb{C}, h, 0, \infty)$, the whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ curve $\eta'$ parameterized by $\gamma$-LQG area, and the boundary-length process $(L_t, R_t)_{t \in \mathbb{R}}$ be as in [the boundary-length Brownian motion of the mating of trees](mating-of-trees-boundary-length-brownian-motion.md).

Let $\equiv$ be the smallest equivalence relation on $\mathbb{R}$ such that $s \equiv t$ whenever $s < t$ and either $L_s = L_t$ and $L_r > L_s$ for every $r \in (s, t)$, or $R_s = R_t$ and $R_r > R_s$ for every $r \in (s, t)$.

Put $\widetilde{L}_t := -e^{-L_t}$ and $\widetilde{R}_t := -e^{-R_t}$, and fix a constant $C \ge 0$, so that the graphs of $\widetilde{L}$ and of $C - \widetilde{R}$ are disjoint subsets of $\mathbb{C} = \mathbb{R}^2$. Let $\cong$ be the finest equivalence relation on $\mathbb{C}$ under which two points are equivalent if they lie on the same vertical line segment with endpoints on the graphs of $\widetilde{L}$ and $C - \widetilde{R}$, or on the same horizontal line segment that never goes above the graph of $\widetilde{L}$ or never goes below the graph of $C - \widetilde{R}$. For $t \in \mathbb{R}$, let $\zeta(t) \in \mathbb{C}/{\cong}$ be the class of the vertical segment with horizontal coordinate $t$. The quotient $\mathbb{C}/{\cong}$, with the path $\zeta$, is the topological mating of the two infinite continuum random trees encoded by $L$ and $R$.

Almost surely:

1. for all $s, t \in \mathbb{R}$, $\eta'(s) = \eta'(t)$ if and only if $s \equiv t$, and the map $\mathbb{R}/{\equiv} \to \mathbb{C}$ induced by $\eta'$ is a homeomorphism;
2. there is a unique map $\Phi : \mathbb{C}/{\cong} \to \mathbb{C}$ with $\Phi(\zeta(t)) = \eta'(t)$ for every $t \in \mathbb{R}$, and $\Phi$ is a homeomorphism.

## Expansion

Break this theorem into pages for the steps of its proof:

1. **Well-definedness.** If $\zeta(s) = \zeta(t)$ then $\eta'(s) = \eta'(t)$. After $\eta'$ first hits a rational point $z$, the later record minima of $L$ correspond to points of the flow line from $z$, visited in order, because flow lines do not separate after merging.
2. **The two quotients agree.** The correspondence between $\mathbb{R}/{\equiv}$ and $\mathbb{C}/{\cong}$ is a homeomorphism.
3. **Multiple points.**
   - $\eta'$ is transient, and every point it hits more than once lies on a flow line or dual flow line started at a different point.
   - Merge points are countable and are triple points.
   - Every multiple point is either a merge point or a point visited a bounded number of times.
   - The preimage of each point is an equivalence class of $\equiv$.
4. **Topology of space-filling maps.** A continuous, transient, space-filling map $\mathbb{R} \to \mathbb{C}$ induces a homeomorphism from the quotient of $\mathbb{R}$ by its fibres onto $\mathbb{C}$.

## Depends on

- [Mating of trees: the boundary lengths of space-filling SLE on a $\gamma$-quantum cone form a correlated Brownian motion](mating-of-trees-boundary-length-brownian-motion.md)
- [Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$](whole-plane-space-filling-sle.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Coinduced topology and the quotient topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Quantum surfaces, $\alpha$-quantum cones, and $\alpha$-quantum wedges](quantum-wedge-and-quantum-cone.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](liouville-quantum-gravity-coordinate-change.md)
- [Equivalence relation](../../../Order/ordered-sets/equivalence-relation.md)
- [The tree coded by a function](../../../Geometry/metric-geometry/real-trees-coded-by-functions/coded-tree.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Mating of trees: the boundary lengths of space-filling SLE on a $\gamma$-quantum cone form a correlated Brownian motion](mating-of-trees-boundary-length-brownian-motion.md)
- [Whole-plane space-filling $\mathrm{SLE}_{\kappa'}$ from $\infty$ to $\infty$](whole-plane-space-filling-sle.md)

## Sources

- B. Duplantier, J. Miller and S. Sheffield, *Liouville quantum gravity as a mating of trees*, Astérisque 427, Société Mathématique de France (2021), [doi:10.24033/ast.1149](https://doi.org/10.24033/ast.1149); read in arXiv:1409.7055v4:
  - §1.3, pp. 20–23, for the topological mating of two trees in a rectangle, and §8.2, p. 142, for its version on the whole plane built from $\widetilde{L}$ and $\widetilde{R}$;
  - Lemma 8.8, p. 143, Lemma 8.15, p. 148, and Theorem 8.18, p. 149, for items 1 and 2;
  - for the expansion: Lemmas 8.8 and 8.9, pp. 143–144; Lemmas 8.11–8.14, pp. 144–148; and Lemmas 8.16 and 8.17, pp. 148–149.

  The authors note after Theorem 8.18 that the peanosphere $\mathbb{R}/{\equiv}$, equivalently the mating $\mathbb{C}/{\cong}$, is almost surely homeomorphic to the plane.
