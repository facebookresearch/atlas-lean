# Isomorphism of finitely presented subgroups of some biautomatic CAT(0) group is undecidable

There is a non-positively curved $4$-dimensional cubical complex with biautomatic fundamental group $G$ and a recursive family of finitely presented subgroups $H_n \subseteq G$ such that no algorithm decides whether $H_n$ is isomorphic to $H_1$.

A finitely generated group is *biautomatic* if it admits a biautomatic structure in the sense of Epstein, Cannon, Holt, Levy, Paterson and Thurston; fundamental groups of compact non-positively curved cubical complexes and hyperbolic groups are examples.

**Theorem (Baumslag–Bridson–Miller–Short).** There exist a non-positively curved $4$-dimensional cubical complex $K$ with biautomatic fundamental group $G$ and a recursive class of finitely presented subgroups $H_n \subseteq G$ $(n \in \mathbb{N})$ such that there is no algorithm to determine whether or not $H_n$ is (abstractly) isomorphic to $H_1$.

Conventions: the subgroups are given by explicit finite presentations and explicit embeddings into $G$; the group $G$ is a direct product $\hat{\Gamma} \times \Gamma$ of a torsion-free word-hyperbolic group $\Gamma$ and an HNN extension $\hat{\Gamma}$ of $\Gamma$ along a maximal cyclic subgroup. As a consequence, there is a closed non-positively curved manifold $M$ of dimension $9$ and a recursive class of finitely presented subgroups of $\pi_1 M$ for which homotopy equivalence of the corresponding covering spaces is undecidable.

## Depends on

- [Word-hyperbolic groups](../../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md)
- [Automatic group](../../../free-groups/automorphisms-of-free-groups/automaticity-of-automorphism-groups-of-free-grou/is-automatic-group.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Groups of type F₃](group-of-type-f3.md)
- [Fibre product of a short exact sequence of groups](../search-problems-for-finite-presentations/fibre-product-of-a-short-exact-sequence.md)
- [Generators of the fibre product of a group quotient with itself](generators-of-quotient-fibre-product.md)
- [A change of stable letter removes an inner twist from an HNN relation](remove-inner-twist-from-hnn-relation.md)

## Expansion

Establish the existence of a group $Q$ with a finite two-dimensional classifying space and unsolvable word problem, the input attributed to Collins and Miller in Section 3. Apply the enhanced Rips construction (Theorem 3.1) to obtain $1\to N\to\Gamma\to Q\to1$, with $N$ finitely generated and $\Gamma$ torsion-free word-hyperbolic, including the properties of the kernel generators used in the HNN construction. Account for the cubical and biautomatic ambient group using Corollary 3.2 and Theorem 4.3(i).

Use the fibre-product generating set as the starting point for the relations-in-the-kernel argument (Theorem 1.2) and the explicit finite presentation in the 1-2-3 Theorem (Theorem 2.2). For each word $w$ in the quotient generators, construct the enlargement $\hat P_w$ of the fibre product, establish its relative HNN presentation by Lemma 4.2, and combine that presentation with the change of stable letter to obtain the explicit embedding into $\hat\Gamma_1\times\Gamma$ in Theorem 4.3(ii).

Justify both directions of $\hat P_w\cong\hat P_1$ if and only if $w=1$ in $Q$. For the forward construction when $w=1$, show that the change of stable letter carries the enlarged subgroup onto $\hat P_1$. For nontrivial $w$, distinguish the groups using the HNN and subgroup centralizer calculations in Lemmas 4.4–4.5 and the failure of finite generation in Lemma 4.6. Use the torsion-free quotient furnished by the finite-dimensional classifying space in the step that requires nonzero powers of a nontrivial quotient element to remain nontrivial.

## Sources

- Gilbert Baumslag, Martin R. Bridson, Charles F. Miller III and Hamish Short, *Fibre products, non-positive curvature, and decision problems*, Comment. Math. Helv. 75 (2000), no. 3, 457–477, https://doi.org/10.1007/s000140050136, read in the open-access publisher copy at https://ems.press/content/serial-article-files/42872: the statement is Theorem B of its introduction, the consequence for manifolds is Corollary C, and the proof is Theorem 4.3 with Lemma 4.4.
