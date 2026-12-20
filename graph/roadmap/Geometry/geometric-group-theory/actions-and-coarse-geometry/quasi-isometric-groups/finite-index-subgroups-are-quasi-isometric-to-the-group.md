# A finite-index subgroup is quasi-isometric to the ambient group

Let $G$ be a group and let $H\le G$ be a subgroup of finite index. Then $H$ is finitely generated if and only if $G$ is finitely generated, and in that case the inclusion $H\hookrightarrow G$ is a quasi-isometry for word metrics of finite generating sets of $H$ and $G$; in particular $H\sim_{QI}G$.

## Depends on

- [Quasi-isometric finitely generated groups](quasi-isometric-finitely-generated-groups.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [The Švarc–Milnor lemma](../orbit-maps/exists-generators.md)
- [Schreier's lemma: finite-index subgroups of finitely generated groups are finitely generated](../../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/schreier-lemma.md)

Further prerequisites to separate are described under Expansion.

## Expansion

For the finite-generation equivalence, separate the converse to Schreier's lemma: a finite generating set of $H$ together with finitely many coset representatives generates $G$.

The linked Švarc–Milnor lemma needs a proper geodesic space, and $(G,d_S)$ is only $(1,1)$-quasi-geodesic. Separate the geometric realisation of the Cayley graph of a finite generating set (Löh, Definition 4.3.6): a proper geodesic metric space in which the vertex inclusion $(G,d_S)\to|\operatorname{Cay}(G,S)|$ is an isometric embedding and a quasi-isometry (Löh, Proposition 4.3.8); the proper discontinuity and cocompactness of the action of a finite-index subgroup $H$ on it; and the composition of the resulting quasi-isometries. Löh instead applies her quasi-geodesic Švarc–Milnor lemma (Proposition 4.4.1) to $(G,d_S)$ directly.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Corollary 4.4.5 and Corollary 4.4.7, part 1.
