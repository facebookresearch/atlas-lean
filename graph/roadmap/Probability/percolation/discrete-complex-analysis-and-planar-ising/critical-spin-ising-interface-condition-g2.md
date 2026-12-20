# Condition G2 for critical spin-Ising interfaces

Consider a domain $U$ made from full plaquettes of a square lattice. It is a bounded connected component cut out by two dual-lattice paths $c_1,c_2$. Each path is edge-simple and non-self-crossing but may contain counterclockwise loops. The paths coincide along initial and terminal portions of at least one edge and are otherwise disjoint. Their common ends $a,b$ are the marks. In the orientation from $a$ to $b$, $c_1$ traces the boundary clockwise and $c_2$ counterclockwise. Use the spin-Ising law at zero external field and the critical inverse temperature $\beta_c=\tfrac12\log(1+\sqrt2)$, with $+1$ spins on the right of $c_1$ (including inner corners) and $-1$ spins on the left of $c_2$ (excluding inner corners). Explore the leftmost domain wall from $a$ to $b$.

The family of these critical interface laws, over all admissible domains and choices of marked ends, satisfies Condition G2.

## Remarks

The source's claims beyond the statement above. "The collection of the laws of the interface of spin Ising model at criticality on square lattice (or on isoradial graphs) […] satisfies Condition G2" (Proposition 4.12, p. 59).

## Depends on

- [Condition G2 for unforced annulus crossings](unforced-annulus-crossing-condition-g2.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Hypercubic lattice $\mathbb{Z}^d$](../../../GraphTheory/graph-families-and-operations/hypercubic-lattice-graphs/hypercubic-lattice.md)
- [Dual square lattice](../../../GraphTheory/planar-graphs-and-minors/self-duality-of-the-square-lattice/dual-lattice.md)
- [Critical inverse temperature $\tfrac{1}{2}\log(1 + \sqrt{2})$ of the square lattice](../../../StatisticalMechanics/exact-solutions/onsager-s-solution-of-the-two-dimensional-ising/the-critical-point-of-the-square-lattice-ising-m/ons-beta-c.md)

## Proof depends on

- [Spin-Ising fermionic martingale in the slit domain](spin-ising-slit-fermionic-martingale.md)
- [Conformal invariance of the critical 2D Ising fermionic observables](conformal-invariance-of-ising-fermionic-observable.md)
- [Condition G2 for unforced annulus crossings](unforced-annulus-crossing-condition-g2.md)

## Expansion

Separate the monotonicity bound on the probability of returning to the inner annulus and the conformal-map estimates of §§4.2.2–4.2.3, including Proposition 4.11.

## Sources

- A. Kemppainen and S. Smirnov, *Random curves, scaling limits and Loewner evolutions*, Ann. Probab. 45 (2017), 698–779, [arXiv:1212.6215v3](https://arxiv.org/abs/1212.6215v3), §§4.2.1–4.2.3, pp. 52–59; admissible domains and Proposition 4.12, p. 59.
- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2), §2.2 and Theorem 5.6 (the observable used in the crossing estimate).
- D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen and S. Smirnov, *Convergence of Ising interfaces to Schramm's SLE curves*, C. R. Math. Acad. Sci. Paris 352 (2014), 157–161, [doi:10.1016/j.crma.2013.12.002](https://doi.org/10.1016/j.crma.2013.12.002), §1, p. 158 (zero field and the critical inverse temperature on the square lattice).
