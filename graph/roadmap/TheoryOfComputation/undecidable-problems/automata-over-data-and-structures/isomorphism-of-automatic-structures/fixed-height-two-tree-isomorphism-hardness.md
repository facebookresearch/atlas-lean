# Isomorphism to a fixed automatic tree of height two is Π⁰₁-hard

There is an automatic rooted tree $T_{\mathrm{Good}}$ of height exactly two such that the set of automatic presentations of trees isomorphic to $T_{\mathrm{Good}}$ is $\Pi^0_1$-hard under computable many-one reductions. Hence deciding isomorphism for a pair of automatic trees of height **at most** two is $\Pi^0_1$-hard. A tree here is ordered by ancestry, with a least element and a finite linearly ordered set of ancestors for each node. Height counts edges, so the root is at level zero.

## Proof sketch

The fixed-structure hardness reduction produces automatic equivalence structures $(D;E)$ all of whose classes are finite. From a presentation of such a structure, the authors compute a tree with a new root, one child for each $E$-class, and one leaf below that child for each member of the class. A class node is represented by a tagged copy of its length-lexicographically least word. The tree for the fixed off-diagonal structure $\mathcal E_{\mathrm{Good}}$ has height two. The constructed tree is isomorphic to it exactly when the input equivalence structure is isomorphic to $\mathcal E_{\mathrm{Good}}$.

## Depends on

- [Automatic structures and presentations](automatic-structure.md)
- [Partially ordered set](../../../../Order/ordered-sets/partial-order.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Computable many-one reductions](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Hardness of isomorphism to one automatic equivalence structure](fixed-equivalence-structure-isomorphism-hardness.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures*](https://arxiv.org/abs/1001.2086v1), §4, Corollary 6 and its construction. See also their [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), §4.2, the fixed-tree corollary and its reduction on equivalence structures with finite classes.
