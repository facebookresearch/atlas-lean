# A quotient by a finite normal subgroup is quasi-isometric to the group

Let $G$ be a group and let $N\trianglelefteq G$ be a finite normal subgroup. Then $G/N$ is finitely generated if and only if $G$ is finitely generated, and in that case the projection $G\to G/N$ is a quasi-isometry for word metrics of finite generating sets; in particular $G\sim_{QI}G/N$.

## Depends on

- [Quasi-isometric finitely generated groups](quasi-isometric-finitely-generated-groups.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [The Švarc–Milnor lemma](../orbit-maps/exists-generators.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)

Further prerequisites to separate are described under Expansion.

## Expansion

The linked Švarc–Milnor lemma needs a proper geodesic space, and $(G/N,d_S)$ is only $(1,1)$-quasi-geodesic. Separate the geometric realisation of the Cayley graph of $G/N$ for a finite generating set (Löh, Definition 4.3.6 and Proposition 4.3.8), the proper discontinuity and cocompactness of the action of $G$ on it through $G\to G/N$ (here the finiteness of $N$ is used), and the composition with the vertex inclusion.

- Prove that if a group $\Gamma$ acts by isometries on a non-empty $(c,b)$-quasi-geodesic space $X$, with $c,b>0$, and some $B\subseteq X$ of finite diameter has $\Gamma\cdot B=X$ and finite set $T=\{\gamma\in\Gamma : \gamma B'\cap B'\ne\emptyset\}$, where $B'$ is the set of points within distance $2b$ of $B$, then $T$ generates $\Gamma$ (Löh, 2022, Proposition 4.4.1).
- Prove that under the same hypotheses every [orbit](../../../../GroupTheory/permutation-groups/group-actions/orbit.md) map $\gamma\mapsto\gamma x$ is a quasi-isometry for any word metric of a finite generating set of $\Gamma$ (Löh, 2022, Proposition 4.4.1).
- Prove that for a finite generating set $S$ of a group $K$, the space $(K,d_S)$ is $(1,1)$-quasi-geodesic (Löh, 2022, Example 4.3.5).
- Prove that the images in $G/N$ of a generating set of $G$ generate $G/N$ (Löh, 2022, proof of Corollary 4.4.7).
- Prove that lifts to $G$ of a generating set of $G/N$, together with the elements of $N$, generate $G$ (Löh, 2022, proof of Corollary 4.4.7).
- Prove that for a finite generating set $S$ of $G/N$, the action of $G$ on $(G/N,d_S)$ by left translation through the projection $G\to G/N$ is isometric (Löh, 2022, proof of Corollary 4.4.7).
- Prove that for this action and $B=\{eN\}$, the set $\{g\in G : gB'\cap B'\ne\emptyset\}$ is finite (stated without proof in Löh, 2022, proof of Corollary 4.4.7).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Corollary 4.4.7, part 2.
