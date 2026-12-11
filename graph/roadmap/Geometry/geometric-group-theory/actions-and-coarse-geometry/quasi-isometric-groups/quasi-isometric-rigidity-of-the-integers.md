# A finitely generated group is quasi-isometric to Z if and only if it is virtually Z

A finitely generated group $G$ is quasi-isometric to $\mathbb{Z}$ if and only if $G$ is virtually $\mathbb{Z}$, that is, $G$ has a subgroup of finite index isomorphic to $\mathbb{Z}$.

## Depends on

- [Quasi-isometric finitely generated groups](quasi-isometric-finitely-generated-groups.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the subgroup isomorphic to $\mathbb{Z}$
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [A finite-index subgroup is quasi-isometric to the ambient group](finite-index-subgroups-are-quasi-isometric-to-the-group.md)
- [Gromov's polynomial growth theorem](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/virtually-nilpotent-of-has-polynomial-gr.md)
- [Bass–Guivarc’h formula for the growth of nilpotent groups](../../growth-types-and-exponential-growth/polynomial-and-intermediate-growth/growth-of-nilpotent-groups.md)

Further prerequisites to separate are described under Expansion.

## Expansion

Separate the easy direction from finite-index invariance; for the converse, either use Gromov's polynomial growth theorem with the classification of finitely generated virtually nilpotent groups of linear growth (Löh, Section 5.3.6, Corollary 5.3.16), or the hyperbolic route through elements of infinite order and their centralizers (Löh, Corollary 6.5.8).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 4.2.14, with proofs in Corollary 5.3.16 and Corollary 6.5.8.
- Mathlib's `IsVirtuallyCyclic` agrees with being virtually $\mathbb{Z}$ for infinite groups.
