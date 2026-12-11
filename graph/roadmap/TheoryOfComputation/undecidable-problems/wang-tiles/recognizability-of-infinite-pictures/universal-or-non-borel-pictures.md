# The universal or non-Borel picture language reduction

Fix $\Sigma=\{a,b\}$. Give $\widehat\Sigma=\Sigma\cup\{\#\}$ the discrete topology and $\Sigma^{\omega,\omega}$ the subspace topology from $\widehat\Sigma^{\omega\times\omega}$ with its product topology. For nondeterministic $1'$-accepting word machines $\mathcal M_z$ and Büchi tiling systems $T_z$ over $\Sigma$, Finkel constructs an injective computable map $H\circ\theta:\mathbb N\to\mathbb N$ with two cases:

- If $L(\mathcal M_z)=\Sigma^\omega$, then $L^B(T_{H(\theta(z))})=\Sigma^{\omega,\omega}$.
- If $L(\mathcal M_z)\ne\Sigma^\omega$, then $L^B(T_{H(\theta(z))})$ is not Borel.

## Depends on

- [One-prime acceptance of infinite words by Turing machines](one-prime-acceptance.md)
- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [The first-row simulation accepting all other pictures](first-row-simulation-with-all-other-pictures.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)

## Expansion

Separate the word transformation $\theta$ from the picture transformation $H$, and the full-space case from the non-Borel case. The latter uses a continuous preimage at a fixed missing word.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). §4 (picture topology) and proof of Theorem 5.11 (the map $H\circ\theta$ and its two cases) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
