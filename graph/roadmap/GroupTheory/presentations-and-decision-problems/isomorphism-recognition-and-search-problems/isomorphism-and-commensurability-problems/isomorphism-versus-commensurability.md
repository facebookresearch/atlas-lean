# The isomorphism and commensurability problems are independent for classes of finite presentations

There is a recursively enumerable class of finite presentations, with uniformly solvable word problem, in which isomorphism is decidable but commensurability is not; and there is one in which commensurability is decidable but isomorphism is not.

Two groups are commensurable if they have isomorphic subgroups of finite index. For a class $\mathcal{C}$ of finite presentations, the isomorphism (commensurability) problem within $\mathcal{C}$ asks for an algorithm that decides, given two presentations from $\mathcal{C}$, whether the groups they define are isomorphic (commensurable). Then (source):

1. there is a recursively enumerable class $\mathcal{C}_1$ of finite presentations of groups, with uniformly solvable word problem, such that the isomorphism problem is solvable but the commensurability problem is unsolvable within $\mathcal{C}_1$ (Theorem 1.1);
2. there is a recursively enumerable class $\mathcal{C}_2$ of finite presentations of groups such that the commensurability problem is solvable but the isomorphism problem is unsolvable within $\mathcal{C}_2$ (Theorem 1.2).

Within the class of all finite presentations, both problems are unsolvable, as are the virtual isomorphism, quasi-isometry and bi-Lipschitz equivalence problems for groups with their word metrics (Lemma 6.1).

## Depends on

- [Group](../../../group-basics/group.md)
- [Solvable word problem](../../word-problem-for-groups/word-problem-solvable.md)
- [Quasi-isometric spaces](../../../../Geometry/metric-geometry/coarse-geometry/quasi-isometries/quasi-isometric.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Finiteness, abelianness, solvability, freeness and solvability of the word problem are undecidable for finite presentations](../markov-properties-of-finite-presentations/standard-properties-of-finite-presentations-undecidable.md)
- [Triviality of finitely presented groups is undecidable](../markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md)
- [Groups with no nontrivial finite quotients](nfq-group.md)
- [The mapping torus of a group automorphism](automorphism-mapping-torus.md)
- [An isomorphism criterion for mapping tori over the same group](mapping-torus-isomorphism-criterion.md)
- [Finite-index subgroups of mapping tori with NFQ base](finite-index-subgroups-of-nfq-tori.md)

## Expansion

The mapping-torus pages give the isomorphism criterion and describe finite-index subgroups over an NFQ base. The encoding also needs the comparison with the untwisted torus (Corollary 2.4) and the free-product specialization (Lemma 2.5 and Corollary 2.6): when $A$ is centerless and both $A$ and $B$ are NFQ with $B\ne 1$, twisting by conjugation by an element of $A$ on the first factor of $A*B$ and fixing the second gives an isomorphism test for whether that element is the identity and a commensurability test for whether it has finite order.

The inputs to these tests are the two central quotient constructions of P. Hall's group using a computable function with nonrecursive range. Proposition 3.2 requires a finitely presented centerless NFQ group $A_1$ with solvable word problem and a recursively enumerable set of words with undecidable torsion problem. Its embedding steps are Clapham's word-problem-preserving embedding and the NFQ embedding of Proposition 3.1. Proposition 3.3 requires a finitely presented centerless NFQ group $A_2$ and a recursively enumerable set of words representing elements of order at most two, with undecidable identity testing on those words. Its embedding steps are Higman's embedding theorem and the same NFQ embedding. The Hall quotient analyses and these three embedding inputs are separate proof obligations.

The reductions in Section 4 require effective finite presentations for the mapping tori determined by the words $z_r$, with $z_0$ the empty word. In the first family, adjoining the cyclic direct factor of order $r+1$ distinguishes the isomorphism types through their abelianizations without changing commensurability; the proof must also establish uniform solvability of the word problem and reduce torsion testing to commensurability with the untwisted member. In the second family, all twists have finite order and hence all members are commensurable; comparison with the untwisted member for isomorphism detects whether $z_r$ represents the identity.

For Lemma 6.1, the four comparisons with the trivial group give the reductions: bi-Lipschitz equivalence to the trivial group detects triviality, whereas virtual isomorphism, commensurability, and quasi-isometry to the trivial group each detect finiteness.

## Sources

- G. Arzhantseva, J.-F. Lafont and A. Minasyan, "Isomorphism versus commensurability for a class of finitely presented groups", Journal of Group Theory 17 (2014), no. 2, 361–378, https://doi.org/10.1515/jgt-2013-0050; read in arXiv:1109.2225v2 (Theorems 1.1 and 1.2, Propositions 3.1, 3.2 and 3.3, Lemma 6.1 and the argument before it, of arXiv:1109.2225v2).
