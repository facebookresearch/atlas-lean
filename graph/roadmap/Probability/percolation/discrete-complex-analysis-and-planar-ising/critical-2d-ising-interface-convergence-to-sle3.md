# Convergence of critical 2D Ising interfaces to $\mathrm{SLE}_3$ and $\mathrm{SLE}_{16/3}$

On uniformly non-degenerate isoradial approximations of a bounded simply connected Dobrushin domain $(\Omega; a, b)$, the critical planar Ising spin interface converges in law to chordal $\mathrm{SLE}_3$, and the critical FK-Ising exploration interface converges to chordal $\mathrm{SLE}_{16/3}$.

Let $(\Omega; a, b)$ be a bounded simply connected planar domain with two distinct prime ends $a, b \in \partial\Omega$, and let $(\Omega_\delta; a_\delta, b_\delta)$ be uniformly non-degenerate $\delta$-isoradial approximations ($\theta_e \in [\eta, \pi/2 - \eta]$, $\eta > 0$) converging in the Carathéodory sense as $\delta \downarrow 0$.

1. **Spin-Ising interface:** Equip the faces $V(G^* \cap \Omega_\delta)$ with the critical Ising Gibbs measure at couplings $e^{-2\beta J_e} = \tan(\theta_e/2)$ and Dobrushin boundary conditions ($+$ along the counterclockwise boundary arc from $b_\delta$ to $a_\delta$, and $-$ along the complementary arc from $a_\delta$ to $b_\delta$). Let $\gamma_\delta^{\mathrm{spin}}$ be the domain-wall interface from $a_\delta$ to $b_\delta$ separating the boundary $+$ and $-$ clusters, resolved at vertices of degree $\ge 4$ with alternating spins by any consistent local turning rule (such as always turning left, always turning right, or independent fair coin flips). Then as $\delta \downarrow 0$, the law of $\gamma_\delta^{\mathrm{spin}}$ converges weakly (in the uniform metric on curves modulo increasing reparameterizations) to chordal $\mathrm{SLE}_3$ in $(\Omega; a, b)$, independently of the tie-breaking rule.

2. **FK-Ising interface:** Under the critical $q = 2$ Fortuin–Kasteleyn random-cluster measure with wired/free Dobrushin boundary conditions on $(\Omega_\delta; a_\delta, b_\delta)$, the law of the unique simple medial exploration interface $\gamma_\delta^{\mathrm{FK}}$ from $a_\delta$ to $b_\delta$ converges weakly as $\delta \downarrow 0$ to chordal $\mathrm{SLE}_{16/3}$ in $(\Omega; a, b)$.

## Expansion

Break this interface-convergence theorem into intermediate results:

1. **Kemppainen–Smirnov precompactness and RSW crossing estimates:** Establish uniform Russo–Seymour–Welsh annulus crossing bounds for the critical Ising and FK-Ising models on isoradial graphs, proving tightness of the interface laws in the curve topology and convergence of Loewner driving functions.
2. **Discrete martingale property of the fermionic observables:** Show that evaluating $F^{\mathrm{spin}}$ and $F^{\mathrm{FK}}$ in the slit domain $\Omega_\delta \setminus \gamma_\delta[0, n]$ yields exact discrete martingales with respect to the exploration filtration.
3. **Identification of the Loewner driving process:** Pass the discrete martingales to the continuum limit via the conformal invariance of the fermionic observables and apply Itô's formula to identify the limiting driving process $W_t$ as $\sqrt{3}\,B_t$ (spin Ising) and $\sqrt{16/3}\,B_t$ (FK-Ising).
4. **Upgrade from Loewner-chain to curve convergence:** Combine driving-function convergence with Kemppainen–Smirnov regularity conditions to conclude weak convergence of the full trace curves.

## Depends on

- [Bulk comparison for the critical FK-Ising fermionic observable](fk-ising-fermionic-observable-bulk-comparison.md)
- [Bulk comparison for the critical spin-Ising fermionic observable](spin-ising-fermionic-observable-bulk-comparison.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [First marginal of the Edwards-Sokal coupling](../../../StatisticalMechanics/random-cluster-model/edwards-sokal-coupling-and-the-fk-representation/the-edwards-sokal-coupling/edwards-sokal-first-marginal.md)

## Proof depends on

- [Bulk comparison for the critical FK-Ising fermionic observable](fk-ising-fermionic-observable-bulk-comparison.md)
- [Bulk comparison for the critical spin-Ising fermionic observable](spin-ising-fermionic-observable-bulk-comparison.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](../schramm-loewner-evolution/sle-phase-transitions-at-four-and-eight.md)
- [First marginal of the Edwards-Sokal coupling](../../../StatisticalMechanics/random-cluster-model/edwards-sokal-coupling-and-the-fk-representation/the-edwards-sokal-coupling/edwards-sokal-first-marginal.md)

## Sources

- D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen, and S. Smirnov, *Convergence of Ising interfaces to Schramm's SLE curves*, C. R. Math. Acad. Sci. Paris 352 (2014), 157–161, [ScienceDirect](https://doi.org/10.1016/j.crma.2013.12.002), Theorem 1 and Theorem 2.
- A. Kemppainen and S. Smirnov, *Random curves, scaling limits and Loewner evolutions*, Ann. Probab. 45 (2017), 698–779, [Project Euclid](https://doi.org/10.1214/15-AOP1074), Section 5.
