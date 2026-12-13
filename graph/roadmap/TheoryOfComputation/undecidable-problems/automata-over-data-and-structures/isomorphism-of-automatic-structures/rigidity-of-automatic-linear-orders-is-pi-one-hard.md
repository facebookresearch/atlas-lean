# Rigidity of automatic scattered linear orders is Π⁰₁-hard

Whether an automatic linear order has no nontrivial automorphism is $\Pi^0_1$-hard, even for scattered orders, and $\Pi^0_1$-complete when the automorphisms are required to be recognizable.

**Corollary.**

1. The set of word automatic presentations of [rigid](scattered-rigid-and-automatically-rigid-linear-orders.md) linear orders, and the set of word automatic presentations of rigid scattered linear orders, are [$\Pi^0_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-hard.
2. The set of word automatic presentations of automatically rigid linear orders, and the set of word automatic presentations of automatically rigid scattered linear orders, are $\Pi^0_1$-complete.

The hardness in both parts comes from the fixed order on pairs of words, where only the language varies. The upper bound in part 2 holds because it can be said in first-order logic that a given regular relation is a nontrivial automorphism, and the first-order theory of an automatic structure is decidable, so the existence of such an automorphism is $\Sigma^0_1$; for the scattered case it also uses that the word automatic presentations of scattered linear orders form a decidable set.

## Depends on

- [Scattered, rigid and automatically rigid linear orders](scattered-rigid-and-automatically-rigid-linear-orders.md)
- [Automatic structure](automatic-structure.md)
- [Arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Rigidity of a regular language under the pair order is Π⁰₁-hard](rigidity-of-regular-languages-under-the-pair-order-is-hard.md)

## Expansion

The upper bound of part 2 rests on two results the source cites rather than proves: decidability of the first-order theory of an [automatic structure](automatic-structure.md), due to Khoussainov and Nerode and recorded there as Theorem 1 of Kuske, Liu and Lohrey, and the $\Pi^0_1$-completeness of the set of pairs of polynomials that never agree, and a good expansion gives each a page: that the first-order theory of a word automatic structure is decidable, which makes "this regular relation is a nontrivial automorphism" a decidable property and the existence of one $\Sigma^0_1$; and that the set of word automatic presentations of scattered linear orders is decidable, which the source records in its Section 2, citing Proposition 4.10 of its reference [21].

The source's other hardness results belong beside this one: rigidity is $\Pi^0_1$-hard for context-free languages under the plain lexicographic order while decidable for regular ones (its Theorems 1 and 3), and for tree automatic presentations rigidity is $\Pi^0_2$-hard, with a scattered linear order whose set of tree automatic presentations is $\Pi^0_1$-hard (its Theorem 6 and Corollary 2).

## Sources

- D. Kuske, "Isomorphisms of scattered automatic linear orders", [arXiv:1204.5653v1](https://arxiv.org/abs/1204.5653v1), the only version readable here and the one whose numbering is used; it appeared as *Theoretical Computer Science* 533:46–63, 2014, doi:[10.1016/j.tcs.2014.03.022](https://doi.org/10.1016/j.tcs.2014.03.022), whose text is paywalled and was not checked, so the published numbering may differ: Corollary 1 with its proof, Theorem 1, Theorem 3, Theorem 6 and Corollary 2 for the surrounding results, and Section 2 for the decidability of the presentations of scattered linear orders.
