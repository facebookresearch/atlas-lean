# A quotient by a finite normal subgroup is quasi-isometric to the group

Let $G$ be a group and let $N\trianglelefteq G$ be a finite normal subgroup. Then $G/N$ is finitely generated if and only if $G$ is finitely generated, and in that case the projection $G\to G/N$ is a quasi-isometry for word metrics of finite generating sets; in particular $G\sim_{QI}G/N$.

## Depends on

- [Quasi-isometric finitely generated groups](quasi-isometric-finitely-generated-groups.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [The Švarc–Milnor lemma](../orbit-maps/exists-generators.md)

Further prerequisites to separate are described under Expansion.

## Expansion

Separate the finite-generation equivalence: images of generators of $G$ generate $G/N$; conversely, lifts of generators of $G/N$ together with the finite subgroup $N$ generate $G$.

The linked Švarc–Milnor lemma needs a proper geodesic space, and $(G/N,d_S)$ is only $(1,1)$-quasi-geodesic. Separate the geometric realisation of the Cayley graph of $G/N$ for a finite generating set (Löh, Definition 4.3.6 and Proposition 4.3.8), the proper discontinuity and cocompactness of the action of $G$ on it through $G\to G/N$ (here the finiteness of $N$ is used), and the composition with the vertex inclusion.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Corollary 4.4.7, part 2.
