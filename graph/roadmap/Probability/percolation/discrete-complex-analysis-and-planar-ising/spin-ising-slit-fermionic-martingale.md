# Spin-Ising fermionic martingale in the slit domain

Take a finite simply connected critical square-lattice spin-Ising domain with Dobrushin boundary conditions, with $-$ spins on the counterclockwise arc from $a_\delta$ to $b_\delta$ and $+$ spins on the other arc. Explore its interface from $a_\delta$ to $b_\delta$. The exploration may use the leftmost or rightmost continuation where the four spins alternate. Write $\mathcal F_n$ for the information revealed by its first $n$ steps and $\Omega_n^\delta$ for the component of the slit domain containing $b_\delta$, marked at the current tip and $b_\delta$.

For a fixed observation point $z^\delta$ in the interior of the diamond domain (a rhombus center), evaluate the spin fermionic observable of Eq. (2.10) in $(\Omega_n^\delta;\gamma_n^\delta,b_\delta)$, retaining its normalization at $b_\delta$. These evaluations form a complex martingale for the growing interface, up to the stopping time when the interface hits the observation point or separates it from $b_\delta$.

## Depends on

- [Smirnov's fermionic Ising observables](smirnov-fermionic-ising-observable.md)
- [Martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)

## Proof depends on

- [Smirnov's fermionic Ising observables](smirnov-fermionic-ising-observable.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)

## Sources

- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2), §2.2.1, pp. 15–17, Eq. (2.10) and Remark 2.4 (normalization and exploration martingale).
- D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen and S. Smirnov, *Convergence of Ising interfaces to Schramm's SLE curves*, C. R. Math. Acad. Sci. Paris 352 (2014), 157–161, [doi:10.1016/j.crma.2013.12.002](https://doi.org/10.1016/j.crma.2013.12.002), §3, p. 160, first paragraphs of the proof of Theorem 1.
