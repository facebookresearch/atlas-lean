# Universality of the critical planar Ising model across isoradial embeddings

For critical Z-invariant planar Ising models on uniformly non-degenerate isoradial graphs of mesh $\delta \downarrow 0$, the scaling limits of fermionic observables, interfaces, and multi-point spin correlations are universal and coincide with those on the square lattice up to explicit local geometric scale factors.

Let $\Omega \subset \mathbb{C}$ be a bounded simply connected domain and let $(\Omega_\delta)$ be discrete approximations of $\Omega$ on planar $\delta$-isoradial graphs $G_\delta$ ($\delta \downarrow 0$) satisfying the uniform bounded-angles condition $\theta_e \in [\eta, \pi/2 - \eta]$ for a fixed $\eta \in (0, \pi/4]$, equipped with critical Z-invariant couplings $e^{-2\beta J_e} = \tan(\theta_e/2)$.

1. **Observable and interface universality:** For every pair of distinct boundary prime ends $a, b \in \partial\Omega$ approximated by $(a_\delta, b_\delta)$, the normalized FK-Ising and spin-Ising fermionic observables converge uniformly on compacts to the same conformally covariant limits $\sqrt{\Phi'(z)}$ and $\sqrt{\Psi'(z)}$, and the Dobrushin spin (respectively FK-Ising) interfaces converge in law to chordal $\mathrm{SLE}_3$ (respectively $\mathrm{SLE}_{16/3}$), independently of the underlying sequence of isoradial lattices.

2. **Spin-correlation universality with $+$ boundary conditions:** For every $n \ge 1$ and every $n$-tuple of distinct interior points $a_1, \dots, a_n \in \Omega$ approximated by faces $a_1^\delta, \dots, a_n^\delta \in V(G_\delta^*)$, the rescaled critical $n$-point spin correlation functions with $+$ boundary conditions satisfy

$$
\delta^{-n/8} \left(\prod_{k=1}^n \mathcal{C}_{\sigma}(a_k^\delta)^{-1}\right) \mathbb{E}_{\Omega_\delta}^+\!\left[\prod_{k=1}^n \sigma_{a_k^\delta}\right] \longrightarrow \bigl\langle \sigma_{a_1} \cdots \sigma_{a_n} \bigr\rangle_{\Omega}^+ \qquad (\delta \downarrow 0),
$$

where the local normalization factors $\mathcal{C}_\sigma(a_k^\delta) > 0$ are explicitly determined local geometric constants independent of $\Omega$, and the continuum correlation functions $\langle \sigma_{a_1} \cdots \sigma_{a_n} \rangle_\Omega^+$ are conformally covariant of weight $1/8$ and identical to those of the critical square-lattice Ising model (an analogous universal limit holds with free boundary conditions, where odd-point correlations vanish by spin-flip symmetry).

## Remarks

Beyond isoradial graphs, Chelkak's s-embedding program (outlined in the ICM 2018 essay cited below) seeks to extend s-holomorphicity and conformal-invariance universality to general weighted planar graphs whose s-embeddings satisfy bounded-angle non-degeneracy and origami regularity conditions, including critical doubly periodic planar Ising models.

## Expansion

Break this universality theorem into intermediate results:

1. **Star-triangle invariance on isoradial lattices:** Verify that Z-invariant weights $x_e = \tan(\theta_e/2)$ are preserved under star-triangle moves, fixing the local full-plane spin normalizations across arbitrary bounded-angle isoradial geometries.
2. **Discrete spinor observables with monodromy:** Define multi-point branching s-holomorphic spinors on double covers of $\Omega_\delta$ branched at $a_1^\delta, \dots, a_n^\delta$ and prove their uniform precompactness as $\delta \downarrow 0$.
3. **Logarithmic derivative identity for spin correlations:** Express discrete logarithmic derivatives of $n$-point spin correlations in terms of subleading coefficients of the branching spinors, and pass to the continuum limit uniformly in the isoradial geometry.
4. **Integration of correlation ratios:** Integrate the universal continuum logarithmic derivatives from near-boundary or pairwise-fusion asymptotics to identify the full $n$-point correlation functions across all uniformly non-degenerate isoradial embeddings.

## Depends on

- [Conformal invariance of the critical 2D Ising fermionic observables](conformal-invariance-of-ising-fermionic-observable.md)
- [Critical square-lattice spin-Ising interface convergence to $\mathrm{SLE}_3$](critical-square-lattice-spin-ising-to-sle3.md)
- [Critical square-lattice FK-Ising interface convergence to $\mathrm{SLE}_{16/3}$](critical-square-lattice-fk-ising-to-sle16-3.md)
- [Chelkak s-embedding and origami map of a planar Ising graph](chelkak-smirnov-s-embedding-of-planar-ising.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)

## Proof depends on

- [Conformal invariance of the critical 2D Ising fermionic observables](conformal-invariance-of-ising-fermionic-observable.md)
- [Critical square-lattice spin-Ising interface convergence to $\mathrm{SLE}_3$](critical-square-lattice-spin-ising-to-sle3.md)
- [Critical square-lattice FK-Ising interface convergence to $\mathrm{SLE}_{16/3}$](critical-square-lattice-fk-ising-to-sle16-3.md)
- [Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs](discrete-holomorphic-harmonicity-and-beurling-regularity.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)

## Sources

- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [Springer](https://doi.org/10.1007/s00222-011-0371-2), Theorem A and Theorem B.
- D. Chelkak, C. Hongler, and K. Izyurov, *Conformal invariance of spin correlations in the planar Ising model*, Ann. of Math. (2) 181 (2015), 1087–1138, [Annals of Mathematics](https://doi.org/10.4007/annals.2015.181.3.5), Theorem 1.1.
- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [Project Euclid](https://doi.org/10.1214/22-AOP1595), Theorem 1.1.
- D. Chelkak, *Planar Ising model at criticality: state-of-the-art and perspectives*, in *Proceedings of the International Congress of Mathematicians (ICM 2018)*, Vol. IV, World Scientific (2018), 2801–2828, [World Scientific](https://doi.org/10.1142/9789813272880_0161), Section 6.
