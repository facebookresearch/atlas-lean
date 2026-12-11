# FK-Ising fermionic martingale in the slit domain

Let $(\Omega_\delta;a_\delta,b_\delta)$ be a finite square-lattice Dobrushin domain at the critical FK-Ising parameters $q=2$ and $p=p_{sd}(2)=\sqrt2/(1+\sqrt2)$. The primal boundary-wiring graph connects the vertices along the counterclockwise arc from $b_\delta$ to $a_\delta$ and leaves the opposite arc free; the dual law reverses the wiring. Explore the medial interface $\gamma^\delta$ from $a_\delta$ to $b_\delta$ between its wired primal and wired dual clusters. Write $\mathcal F_n=\sigma(\gamma^\delta[0,n])$ for the exploration filtration. For a fixed medial edge $z$, use the FK fermion with **target-based winding**: the complex phase at $z$ is $\exp(\tfrac i2 W_{\gamma^\delta}(z,b_\delta))$, where $W_{\gamma^\delta}(z,b_\delta)$ is the signed winding between $z$ and $b_\delta$ in the convention of Definition 3.14.

Evaluate this observable in the slit Dobrushin domain with start at $\gamma_n^\delta$ and the same target $b_\delta$. The evaluation process is a bounded complex martingale for $\mathcal F_n$: its real and imaginary parts are bounded martingales. With values at already explored or cut-off edges taken from the conditional-expectation convention, the process is

$$
M_n^\delta(z)=\mathbb E\!\left[\mathbf 1_{\{z\in\gamma^\delta\}}\exp\!\left(\tfrac i2 W_{\gamma^\delta}(z,b_\delta)\right)\ \middle|\ \mathcal F_n\right].
$$

The product in the expectation is zero when the interface does not visit $z$.

## Depends on

- [Smirnov's fermionic Ising observables](smirnov-fermionic-ising-observable.md)
- [Martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Random-cluster probability with a boundary wiring](../../../StatisticalMechanics/random-cluster-model/fkg-inequality-and-monotonicity-of-random-cluste/bc-prob.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Hypercubic lattice $\mathbb{Z}^d$](../../../GraphTheory/graph-families-and-operations/hypercubic-lattice-graphs/hypercubic-lattice.md)
- [Dual square lattice](../../../GraphTheory/planar-graphs-and-minors/self-duality-of-the-square-lattice/dual-lattice.md)
- [Self-dual point $p_{sd}(q) = \sqrt q/(1 + \sqrt q)$](../../../StatisticalMechanics/random-cluster-model/critical-point-of-the-random-cluster-model/the-self-dual-point-of-the-planar-random-cluster/self-dual-point.md)

## Proof depends on

- [Smirnov's fermionic Ising observables](smirnov-fermionic-ising-observable.md)
- [Martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Sources

- H. Duminil-Copin and S. Smirnov, *Conformal invariance of lattice models*, in *Probability and Statistical Physics in Two and More Dimensions*, Clay Math. Proc. 15 (2012), 213–276, [authors' copy](https://www.ihes.fr/~duminil/publi/2011smirnovduminil.pdf), §3.3, pp. 231–233 (marked Dobrushin domain and boundary wiring), Definition 3.14, p. 233, Eq. (3.5) (winding convention), §6.3, p. 256, Lemma 6.6 and its proof (conditional expectation).
- S. Smirnov, *Conformal invariance in random cluster models. I. Holomorphic fermions in the Ising model*, Ann. of Math. (2) 172 (2010), 1435–1467, [doi:10.4007/annals.2010.172.1435](https://doi.org/10.4007/annals.2010.172.1435), §2, pp. 1438–1441 (square-lattice FK observable and its winding).
