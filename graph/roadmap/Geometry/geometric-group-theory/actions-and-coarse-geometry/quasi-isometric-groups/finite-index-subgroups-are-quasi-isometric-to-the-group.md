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
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)

Further prerequisites to separate are described under Expansion.

## Expansion

The linked Švarc–Milnor lemma needs a proper geodesic space, and $(G,d_S)$ is only $(1,1)$-quasi-geodesic. Separate the geometric realisation of the Cayley graph of a finite generating set (Löh, Definition 4.3.6): a proper geodesic metric space in which the vertex inclusion $(G,d_S)\to|\operatorname{Cay}(G,S)|$ is an isometric embedding and a quasi-isometry (Löh, Proposition 4.3.8); the proper discontinuity and cocompactness of the action of a finite-index subgroup $H$ on it; and the composition of the resulting quasi-isometries. Löh instead applies her quasi-geodesic Švarc–Milnor lemma (Proposition 4.4.1) to $(G,d_S)$ directly.

- Prove that if a group $\Gamma$ acts by isometries on a non-empty $(c,b)$-quasi-geodesic space $X$, with $c,b>0$, and some $B\subseteq X$ of finite diameter has $\Gamma\cdot B=X$ and finite set $T=\{\gamma\in\Gamma : \gamma B'\cap B'\ne\emptyset\}$, where $B'$ is the set of points within distance $2b$ of $B$, then $T$ generates $\Gamma$ (Löh, 2022, Proposition 4.4.1).
- Prove that under the same hypotheses every [orbit](../../../../GroupTheory/permutation-groups/group-actions/orbit.md) map $\gamma\mapsto\gamma x$ is a quasi-isometry for any word metric of a finite generating set of $\Gamma$ (Löh, 2022, Proposition 4.4.1).
- Prove that for a finite generating set $S$ of a group $K$, the space $(K,d_S)$ is $(1,1)$-quasi-geodesic (Löh, 2022, Example 4.3.5).
- Prove that for a finite set $B$ of representatives of the cosets $Hg$ of $H$ in $G$, $H\cdot B=G$ (Löh, 2022, proof of Corollary 4.4.5).
- Prove that for a finite generating set $S$ of $G$, the set $B'$ of elements of $G$ within $d_S$-distance $2$ of $B$ is finite (Löh, 2022, proof of Corollary 4.4.5).
- Prove that the set $\{h\in H : hB'\cap B'\ne\emptyset\}$ is finite (Löh, 2022, proof of Corollary 4.4.5).
- Prove that a finite generating set of $H$ together with a finite set of representatives of the cosets of $H$ generates $G$ (Löh, 2022, proof of Corollary 4.4.7).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Corollary 4.4.5 and Corollary 4.4.7, part 1.
