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

- Prove that a finitely generated group quasi-isometric to $\mathbb Z$ has linear growth (stated without proof in Löh, 2022, Section 5.3.6, proof of Corollary 5.3.16).
- Prove that a finite-index [subgroup](../../../../GroupTheory/group-basics/subgroup.md) of a finitely generated group of linear growth has linear growth (stated without proof in Löh, 2022, Section 5.3.6, proof of Corollary 5.3.16).
- Prove that if a finitely generated [nilpotent group](../../../../GroupTheory/commutators-and-engel-conditions/nilpotent-group.md) $H$ with [lower central series](../../../../GroupTheory/commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/lower-central-series.md) $C^{(0)}(H) = H$, $C^{(j+1)}(H) = [H, C^{(j)}(H)]$ has linear growth, then $\operatorname{rk}_{\mathbb Z}\bigl(C^{(0)}(H)/C^{(1)}(H)\bigr) = 1$ and $\operatorname{rk}_{\mathbb Z}\bigl(C^{(j)}(H)/C^{(j+1)}(H)\bigr) = 0$ for every $j \ge 1$ (Löh, 2022, Section 5.3.6, proof of Corollary 5.3.16).
- Prove that a finitely generated [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) of rank $0$ is finite and a finitely generated abelian group of rank $1$ is virtually $\mathbb Z$ (stated without proof in Löh, 2022, Section 5.3.6, proof of Corollary 5.3.16).
- Prove that a group $H$ with a finite [normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md) $N$ such that $H/N$ is virtually $\mathbb Z$ is virtually $\mathbb Z$ (stated without proof in Löh, 2022, Section 5.3.6, proof of Corollary 5.3.16).
- Prove that a group with a finite-index subgroup that is virtually $\mathbb Z$ is itself virtually $\mathbb Z$ (stated without proof in Löh, 2022, Section 5.3.6, proof of Corollary 5.3.16).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 4.2.14, with proofs in Corollary 5.3.16 and Corollary 6.5.8.
- Mathlib's `IsVirtuallyCyclic` agrees with being virtually $\mathbb{Z}$ for infinite groups.
