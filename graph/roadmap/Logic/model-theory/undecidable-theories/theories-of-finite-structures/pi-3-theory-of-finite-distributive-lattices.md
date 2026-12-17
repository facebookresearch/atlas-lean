# The ∀∃∀-theory of finite distributive lattices is hereditarily undecidable

The set of $\Pi_3$ sentences, of the form $\forall\exists\forall$, true in all finite distributive lattices is hereditarily undecidable, and so is the set of $\Sigma_3$ sentences true in them.

**Theorem (Nies).** Let F-DistrLattices be the class of finite distributive lattices, viewed as structures in the language of partial orders. Then, in the sense of [hereditarily undecidable theories](interpretability-and-hereditary-undecidability.md):

1. $\Sigma_3\text{-}\mathrm{Th}(\text{F-DistrLattices})$ is hereditarily undecidable (Corollary 4.4);
2. $\Pi_3\text{-}\mathrm{Th}(\text{F-DistrLattices})$ is hereditarily undecidable (Theorem 4.8).

In particular both fragments are undecidable. According to the source, $\Pi_2\text{-}\mathrm{Th}$ of finite distributive lattices in the lattice language is decidable, and whether $\Sigma_2\text{-}\mathrm{Th}(\text{F-DistrLattices})$ is undecidable is left open.

## Depends on

- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of finite nice bipartite graphs is hereditarily undecidable](sigma-2-theory-of-restricted-finite-bipartite.md)
- [The ∃∀-theory of finite bipartite graphs is hereditarily undecidable](sigma-2-theory-of-finite-bipartite-graphs-is.md)
- [Relation Symbol](../relation-symbol.md)
- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)

## Expansion

- Define, for classes $\mathcal C$ and $\mathcal D$ of structures, that $\mathcal C$ is $\Sigma_k$-elementarily definable with parameters in $\mathcal D$: there are $\Sigma_k$ formulas with parameter variables $\bar p$, one defining a universe and, for each [relation symbol](../relation-symbol.md) of $\mathcal C$ including equality, one defining the relation and one defining its complement, such that every member of $\mathcal C$ is isomorphic to the structure these formulas define in some member of $\mathcal D$ at some parameters for which the defined universe is nonempty, each pair of formulas defines complementary relations on it and the formula for equality defines a congruence (Nies, 1996, Section 3).
- Define $\mathcal C$ to be $\Sigma_k$-elementarily definable in $\mathcal D$ when this holds with formulas that use no parameters (Nies, 1996, Section 3).
- Prove that if $\mathcal C$ is $\Sigma_k$-elementarily definable in $\mathcal D$, the language of $\mathcal C$ contains equality, $r \ge 2$, $k \ge 1$ and $\Sigma_r\text{-}\mathrm{Th}(\mathcal C)$ is [hereditarily undecidable](interpretability-and-hereditary-undecidability.md), then $\Sigma_{r+k-1}\text{-}\mathrm{Th}(\mathcal D)$ is hereditarily undecidable (Nies, 1996, Transfer Lemma 3.1(i)).
- Prove that if $\mathcal C$ is $\Sigma_k$-elementarily definable with parameters in $\mathcal D$, the language of $\mathcal C$ contains equality, $r \ge 2$, $k \ge 1$ and $\Pi_{r+1}\text{-}\mathrm{Th}(\mathcal C)$ is hereditarily undecidable, then $\Pi_{r+k}\text{-}\mathrm{Th}(\mathcal D)$ is hereditarily undecidable (Nies, 1996, Transfer Lemma 3.1(ii)).
- Prove that every finite [partial order](../../../../Order/ordered-sets/partial-order.md) is isomorphic to the set of nonzero join-irreducible elements of some finite distributive lattice with least element $0$, ordered by the lattice order (used without proof in Nies, 1996, proof of Proposition 4.1, citing Grätzer, *General lattice theory*, 1978).
- Prove that in finite lattices the nonzero join-irreducible elements are defined by a single $\Sigma_2$ formula in the language of [partial orders](../../../../Order/ordered-sets/partial-order.md) (Nies, 1996, proof of Proposition 4.1).
- Prove that the class of finite partial orders is $\Sigma_2$-elementarily definable in F-DistrLattices (Nies, 1996, Proposition 4.1).
- Prove that the class of finite undirected graphs with at least three vertices is $\Sigma_1$-elementarily definable in the class of finite lattices viewed as partial orders (used without proof in Nies, 1996, proof of Theorem 4.3, citing Lerman, Appendix A).
- Prove that for every finite relational language $L$ the class of finite $L$-structures is $\Sigma_1$-elementarily definable in the class of finite undirected graphs with at least three vertices (Nies, 1996, proofs of Theorems 4.2 and 4.3).
- Prove that $\Sigma_2\text{-}\mathrm{Th}$ of the class of finite partial orders is hereditarily undecidable (Nies, 1996, Theorem 4.3).
- Define F-BiGraphs* as the class of finite bipartite graphs with at least three vertices on each side in which every vertex is joined to at least two vertices and no vertex is joined to every vertex of the other side (Nies, 1996, Section 4).
- Prove that $\Pi_3\text{-}\mathrm{Th}(\text{F-BiGraphs*})$ is hereditarily undecidable (stated without proof in Nies, 1996, proof of Theorem 4.8).
- Prove that F-BiGraphs* is $\Sigma_1$-elementarily definable with parameters in F-DistrLattices (Nies, 1996, proof of Theorem 4.8).

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 1, the conventions before Section 2, Section 3 (the Transfer Lemma), Proposition 4.1, Theorem 4.3, Corollaries 4.4 and 4.7, Theorem 4.8 and Table 2.
