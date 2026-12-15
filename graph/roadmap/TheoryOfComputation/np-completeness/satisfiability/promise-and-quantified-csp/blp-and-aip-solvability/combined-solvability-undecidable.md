# BLP+AIP solvability is undecidable on left domains of size at most five, as a statement

This is the statement that there is no algorithm that, given a finite promise template $(\mathbb A,\mathbb B)$ with $|A|\le5$, decides whether BLP+AIP solves $\mathrm{PCSP}(\mathbb A,\mathbb B)$. In other words, it states that $\mathcal S^{\mathrm{BLP+AIP}}_5$ is undecidable. It is the relaxation requiring a *compatible* rational and integer solution whose power is at issue. The bound five applies only to $A$ and is not asserted to be minimal. This is a result of Larrauri (arXiv:2504.04639) (not read; unverified).

## Expansion

A good expansion adds pages for the source's interpretation in the minion of compatible pairs (§9.3.1) and for its combination with the finite-template construction, each citing its locator.

## Depends on

- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [Decidability by a machine](../../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Minion homomorphisms characterize relaxation solvability](minion-characterization.md)
- [Undecidability for the grid with doubling relations, as a statement](doubling-grid-tiling.md)
- [Representing bounded-arity minors by a promise template, as a statement](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 3.3(2), Proposition 5.2(2) and §9.3.1.
