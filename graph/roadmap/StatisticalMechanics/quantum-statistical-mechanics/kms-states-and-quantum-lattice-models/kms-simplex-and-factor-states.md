# Choquet simplex structure and factor extremal KMS states

The set $K_\beta(\tau)$ of all $(\tau, \beta)$-KMS states is a weak*-compact convex Choquet simplex whose extreme points are the factor KMS states.

Let $(\mathcal{A}, \tau)$ be a unital $C^*$-dynamical system and fix $\beta \in \mathbb{R} \setminus \{0\}$. Let $K_\beta(\tau)$ denote the set of all $(\tau, \beta)$-KMS states on $\mathcal{A}$, equipped with the weak* topology on the dual $\mathcal{A}^*$.

**Theorem (Bratteli–Robinson).**

1. (Compactness, convexity, and Choquet simplex.) The set $K_\beta(\tau)$ is a weak*-compact convex subset of the state space $E_{\mathcal{A}}$ and forms a Choquet simplex: when $\mathcal{A}$ is separable, every $\omega \in K_\beta(\tau)$ admits a unique central disintegration into extreme points of $K_\beta(\tau)$.

2. (Extreme KMS states are factors.) A state $\omega \in K_\beta(\tau)$ is an extreme point of $K_\beta(\tau)$ if and only if its GNS von Neumann algebra $\mathcal{M} = \pi_\omega(\mathcal{A})''$ is a factor (has trivial center $\mathcal{M} \cap \mathcal{M}' = \mathbb{C} I$). Non-uniqueness $|K_\beta(\tau)| > 1$ therefore expresses phase coexistence, with extremal (factor) KMS states playing the role of pure thermodynamic phases.

## Depends on

- [Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system](kms-state-condition.md): $(\tau, \beta)$-KMS condition
- [Existence of a unit cyclic vector in the GNS space](../../../Analysis/operator-algebras/representations-and-states/gns-construction/exists-gns-cyclic-vector.md): GNS Hilbert space and representation $\pi_\omega$ of a $C^*$-algebra state
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md): the topology on $\mathcal{A}^*$.
- [Choquet simplex](../../../Analysis/banach-spaces/duality-and-weak-topologies/choquet-theory/choquet-simplex.md): uniqueness of a maximal representing measure.
- [Von Neumann factors and factor states](../../../Analysis/operator-algebras/von-neumann-algebras/concrete-von-neumann-algebras/factor-states.md): the scalar-center condition in clause 2.
- [Central decomposition of a state](../../../Analysis/operator-algebras/representations-and-states/gns-construction/central-decomposition.md): disintegration over the full GNS center in clause 1.

## Proof depends on

- [Stationarity of KMS states](kms-stationarity.md): every KMS state is $\tau$-invariant
- [Existence of a unit cyclic vector in the GNS space](../../../Analysis/operator-algebras/representations-and-states/gns-construction/exists-gns-cyclic-vector.md): GNS cyclic representation $\pi_\omega$ and its bicommutant $\pi_\omega(\mathcal{A})''$

## Expansion

Clarify how the simplex clause treats $K_\beta(\tau)=\varnothing$: the linked definition requires a nonempty set. Link the proof steps identifying extremality with factoriality and, in the separable case, the maximal representing measure on the KMS simplex with the central measure on the state space under inclusion.

## Sources

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, Theorem 5.3.30, [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
- C. Bruce, M. Laca and T. Takeishi, *Partition Functions as C\*-Dynamical Invariants and Actions of Congruence Monoids*, Communications in Mathematical Physics 382 (2021), 1165–1203. [arXiv:1911.00793v3](https://arxiv.org/abs/1911.00793v3), §2, p. 4, opening paragraph (convexity and the Choquet simplex assertion for unital algebras).
