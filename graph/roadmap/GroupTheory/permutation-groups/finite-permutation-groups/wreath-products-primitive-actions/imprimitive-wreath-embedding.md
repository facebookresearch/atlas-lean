# Embedding an imprimitive permutation group in a wreath product

Let $G\le\operatorname{Sym}(X)$ act transitively on a finite set $X$ and preserve a partition $\mathcal P$ other than the singleton partition and $\{X\}$. Let $H$ be the permutation group induced by $G$ on $\mathcal P$. Choose a part $B$ and let $A$ be the permutation group induced on $B$ by its setwise stabilizer $G_B=\{g\in G:gB=B\}$. There is an embedding of $G$ in $A\wr_{\mathcal P}H$: after identifying $X$ with $B\times\mathcal P$ by a suitable bijection, the given action of $G$ is the restriction of the imprimitive action of this wreath product.

## Depends on

- [Primitive and imprimitive actions](primitive-action.md)
- [Invariant partition of a group action](invariant-partition.md)
- [Permutational wreath product](permutational-wreath-product.md)
- [Imprimitive action of a wreath product](imprimitive-wreath-action.md)
- [Stabilizer of a point under a group action](../../group-actions/stabilizer-group-action.md)
- [A group action is a homomorphism to the symmetric group](../../group-actions/action-as-homomorphism-to-symmetric-group.md)
- [The image of a group homomorphism is a subgroup](../../../group-basics/homomorphism-image-subgroup.md)
- [Transitive action](../../group-actions/transitive-action.md)
- [Symmetric group: the group of permutations of a set](../../../automorphisms/automorphism-groups/symmetric-group.md)
- [Subgroup](../../../group-basics/subgroup.md)

## Proof depends on

- [An orbit is in bijection with the cosets of the stabilizer](../../group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [A homomorphism from a group is injective if and only if its kernel is trivial](../../../group-basics/homomorphisms-and-isomorphism-theorems/injective-iff-trivial-kernel.md)

## Expansion

- Prove that in left-action notation, choosing left coset representatives $r_1, \dots, r_m \in G$ for the block stabilizer $T = G_B$ indexing $\mathcal{P} = \{B_1, \dots, B_m\}$ with $B_j = r_j B$ and $r_1 = 1$ (so $B_1 = B$) defines unique elements $\tilde{g}_j \in T$ by $g r_j = r_{g \cdot j} \tilde{g}_j$ for all $g \in G$ and $1 \le j \le m$, satisfying the cocycle relation $\widetilde{(gh)}_j = \tilde{g}_{h \cdot j} \tilde{h}_j$ (Hulpke, 2010, Section II.4, proof of Theorem II.49, p. 45).
- Prove that the map $\mu \colon G \to A \wr_{\mathcal{P}} H = A^{\mathcal{P}} \rtimes H$ sending $g \mapsto (f_g, \psi(g))$, where $\psi \colon G \to H$ is the left action on $\mathcal{P}$, $\varphi \colon T \to A$ is the left action on $B$, and $f_g(j) = \varphi(\tilde{g}_{g^{-1} \cdot j})$, is a group homomorphism under the left-action wreath multiplication $(f_1, h_1)(f_2, h_2) = (j \mapsto f_1(j) f_2(h_1^{-1} \cdot j), h_1 h_2)$ (Hulpke, 2010, Section II.4, proof of Theorem II.49, pp. 45–46).
- Prove that $\mu \colon G \to A \wr_{\mathcal{P}} H$ is injective (Hulpke, 2010, Section II.4, proof of Theorem II.49, p. 46).
- Prove that the transitivity of $G$ on $\mathcal{P}$ and of $T$ on $B$ implies that $\mu(G)$ acts transitively on $B \times \mathcal{P}$ under the imprimitive action of $A \wr_{\mathcal{P}} H$ (stated without proof in Hulpke, 2010, Section II.4, proof of Theorem II.49, p. 46).
- Prove that with $r_1 = 1$ ($B_1 = B$) and a basepoint $x_0 \in B$, $\mu(\operatorname{Stab}_G(x_0)) \le \operatorname{Stab}_{A \wr_{\mathcal{P}} H}(x_0, B)$ (Hulpke, 2010, Section II.4, proof of Theorem II.49, p. 46).
- Prove that if $\mu \colon G \to K$ is an injective homomorphism between groups acting on finite sets $X$ and $Y$ of the same cardinality, with $G$ acting transitively on $X$ and $\mu(G)$ acting transitively on $Y$, and $\mu(\operatorname{Stab}_G(x_0)) \le \operatorname{Stab}_K(y_0)$ for some $x_0 \in X$ and $y_0 \in Y$, then $g \cdot x_0 \mapsto \mu(g) \cdot y_0$ is a well-defined $G$-equivariant bijection identifying the $G$-action on $X$ with the restriction of the $K$-action on $Y$ via $\mu$ (used without proof in Hulpke, 2010, Section II.4, proof of Theorem II.49, p. 46).

## Sources

- P. J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §3.1.3, setup on pp. 70–71 and Theorem 3.1.4, p. 71; §2.1.2, p. 43 for the transitivity convention.
- A. Hulpke, [*Notes on Computational Group Theory*](https://www.math.colostate.edu/~hulpke/CGT/cgtnotes.pdf), Spring 2010, §II.4, Theorem II.49, pp. 45–46 (the embedding as permutation groups).
