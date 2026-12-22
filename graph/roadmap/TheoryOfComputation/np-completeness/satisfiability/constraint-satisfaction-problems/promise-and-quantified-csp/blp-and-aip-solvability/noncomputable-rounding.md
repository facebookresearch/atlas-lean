# AIP and BLP can lack a computable minion rounding rule, as a statement

This is the statement that, for each $\mathcal Q\in\{\mathrm{AIP},\mathrm{BLP}\}$, there is a finite template $(\mathbb A,\mathbb B)\in\mathcal S^{\mathcal Q}_2$ for which a minion homomorphism $\mathscr M_{\mathcal Q}\to\mathrm{Pol}(\mathbb A,\mathbb B)$ exists, but **none is computable**. The template may depend on $\mathcal Q$. Coefficient vectors have the plain encoding: integers in decimal, rationals as reduced fractions, and tuples as delimited lists. Polymorphisms between the finite domains may be given by their tables. This is a result of Larrauri (arXiv:2504.04639) (not read; unverified).

## Expansion

A good expansion adds pages for the steps of the source's proofs (Theorem 8.3 and §§9.1.2 and 9.2.2), each citing its locator.

## Depends on

- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The affine integer minion](affine-integer-minion.md)
- [The basic linear programming minion](basic-linear-minion.md)
- [The polymorphism minion of a promise template](../polymorphism-minion-of-a-promise-template.md)
- [Minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Proof depends on

- [Minion homomorphisms characterize relaxation solvability](minion-characterization.md)
- [A tile system with no computable quadrant tiling, as a statement](noncomputable-quadrant-tiling.md)
- [Representing bounded-arity minors by a promise template, as a statement](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §2 (encoding after Theorem 2.1), Theorems 3.1(4), 3.2(4) and 8.3; §10 on search versus decision.
