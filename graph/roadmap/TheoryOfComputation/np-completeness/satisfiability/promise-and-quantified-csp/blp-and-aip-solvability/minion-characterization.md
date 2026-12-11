# Minion homomorphisms characterize relaxation solvability

Let $\mathbb A\to\mathbb B$ be a finite promise template, and fix $\mathcal Q\in\{\mathrm{AIP},\mathrm{BLP},\mathrm{BLP+AIP}\}$. Then

$$
\mathcal Q\text{ solves }\mathrm{PCSP}(\mathbb A,\mathbb B)\quad\Longleftrightarrow\quad \mathscr M_{\mathcal Q}\to\mathrm{Pol}(\mathbb A,\mathbb B).
$$

The arrow on the right asks for one assignment $f\mapsto\xi(f)$ on all arities: each $n$-ary coefficient vector (or compatible pair) gets a polymorphism $\mathbb A^n\to\mathbb B$, and $\xi(f^\pi)=\xi(f)^\pi$ for every minor map $\pi$. Mere existence of this assignment suffices; computability is not a hypothesis. The AIP and BLP cases are due to Barto, Bulín, Krokhin and Opršal, and the combined case to Brakensiek, Guruswami, Wrochna and Živný.

## Expansion

A good expansion adds pages for the steps of the proofs in the cited works of Barto, Bulín, Krokhin and Opršal (AIP and BLP) and of Brakensiek, Guruswami, Wrochna and Živný (BLP+AIP), each citing its locator.

## Depends on

- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The affine integer minion](affine-integer-minion.md)
- [The basic linear programming minion](basic-linear-minion.md)
- [The minion of compatible BLP and AIP pairs](compatible-pair-minion.md)
- [The polymorphism minion of a promise template](../polymorphism-minion-of-a-promise-template.md)
- [Minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” arXiv:2504.04639v4 (25 May 2026; listed among the accepted papers of FOCS 2025), Theorem 2.1.
- L. Barto, J. Bulín, A. Krokhin and J. Opršal, “Algebraic Approach to Promise Constraint Satisfaction,” *J. ACM* 68(4), 2021, doi:10.1145/3457606.
- J. Brakensiek, V. Guruswami, M. Wrochna and S. Živný, “The Power of the Combined Basic LP and Affine Relaxation for Promise CSPs,” *SIAM J. Comput.* 49, 2020, doi:10.1137/20M1312745.
