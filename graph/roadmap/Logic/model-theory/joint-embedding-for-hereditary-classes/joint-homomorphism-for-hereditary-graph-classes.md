# Joint homomorphism for hereditary graph classes is undecidable

There is no algorithm that decides, given finitely many forbidden induced subgraphs, whether any two finite graphs avoiding them map homomorphically into a common such graph.

**Theorem (Braunfeld).** There is no algorithm that, given a finite set $\mathcal F$ of finite graphs, decides whether the hereditary graph class $\mathrm{Forb}(\mathcal F)$ of finite graphs with no induced subgraph isomorphic to a member of $\mathcal F$ has the [joint homomorphism property](joint-homomorphism-property.md), that is, whether for all $A, B \in \mathrm{Forb}(\mathcal F)$ some $C \in \mathrm{Forb}(\mathcal F)$ admits graph homomorphisms from $A$ and from $B$. This is Theorem 1.3 of arXiv:1903.11932v4, proved by a reduction from the tiling problem.

Graphs are in the language with the edge relation only. In a language with relations for both edges and non-edges the analogous statement follows directly from the undecidability of the joint embedding property, since the forbidden structures can be chosen so that every homomorphism is an embedding (Proposition 5.2 of the source); in the pure graph language more work is needed, because the JHP is not invariant under quantifier-free interdefinable changes of language. This answers a question of Bodirsky.

## Depends on

- [Joint homomorphism property](joint-homomorphism-property.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Joint embedding for hereditary graph classes is undecidable](joint-embedding-for-hereditary-graph-classes.md)
- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Augmenting a graph with five-rim wheels](wheel-augmentation.md)
- [Proper homomorphic images of the five-rim wheel contain a four-clique](w5-proper-images-contain-k4.md)

## Expansion

Proposition 5.2 treats the language naming both adjacency and distinct nonadjacency. Preserving these two irreflexive relations makes every homomorphism an induced embedding. In the pure graph language an arbitrary homomorphism between class members can still identify nonadjacent vertices; the intended embedding conclusion concerns only the maps from the two canonical models.

The proof of Theorem 5.13 uses [wheel augmentation](wheel-augmentation.md) to protect nonadjacent pairs of coding basepoints. If the target has no $K_4$, the [five-rim wheel obstruction](w5-proper-images-contain-k4.md) prevents a homomorphism from identifying the two attachment vertices or making their images adjacent. The remaining embedding checks are to rule out identifications and new edges between a non-basepoint and vertices outside its attached coding wheel, using the restrictions of Definition 4.11, and to rule them out within a coding wheel by forbidding its proper images.

The canonical-model membership argument in Lemmas 5.9 and 5.11 has a gap. Mapping the rim of $W_7$ in cyclic order to $0,1,2,3,4,0,1$ on the cyclically labeled rim of $W_5$, and the hub to the hub, gives a surjective homomorphism. Thus the stated forbidden proper images include $W_5$, although the augmentation inserts induced copies of $W_5$. The augmented canonical models are therefore not admissible under the stated constraints.

Both directions of the tiling equivalence remain open in this expansion. A tiling solution must give a joint embedding procedure that respects the additional forbidden graphs (Lemma 5.12). In the reverse direction, the joint homomorphism property for finite members must give a common witness for the two countable canonical models once their admissibility is established. The maps into that witness must be shown to be embeddings, after which the grid and tile constraints yield a valid tiling (Theorem 5.13 and Section 3.6).

## Sources

- S. Braunfeld, "The undecidability of joint embedding and joint homomorphism for hereditary graph classes", *Discrete Mathematics & Theoretical Computer Science* 21(2), Permutation Patterns 2018, 2019, paper 9, <https://doi.org/10.23638/DMTCS-21-2-9>; numbers from arXiv:1903.11932v4, <https://arxiv.org/abs/1903.11932v4>: Section 5: Theorem 5.1, Proposition 5.2, Definition 5.3, Fact 5.4 and Theorem 5.13 (the constructed class has the JHP iff the tiling problem has a solution).
- S. W. Braunfeld, *Infinite Limits of Finite-Dimensional Permutation Structures, and their Automorphism Groups: Between Model Theory and Combinatorics*, PhD dissertation, Rutgers, The State University of New Jersey, 2018; read as arXiv:1805.04219v1, <https://arxiv.org/abs/1805.04219v1>: Theorems 9.1.3, 9.6.1 and 9.6.17 of that version (the same result; Theorem 9.6.17 states that the constructed class has the JHP iff the tiling problem has a solution).
