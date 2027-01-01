# Isomorphism of automatic trees of height at most n is Π⁰₂ₙ₋₃-complete

For automatic trees, each additional level of height raises the complexity of isomorphism by two quantifier alternations, and for trees of arbitrary finite height it is as hard as true arithmetic.

**Theorem.** A *tree* is a structure $(V; \le)$ where $\le$ is a partial order with a least element and the set of ancestors of every node is a finite linear order; its height is the supremum of the levels $|\{y : y < x\}|$ of its nodes. Let $\mathcal T_n$ be the class of [automatic](automatic-structure.md) trees of height at most $n$.

1. For every $n \ge 2$, the isomorphism problem for $\mathcal T_n$ is complete for the class [$\Pi^0_{2n-3}$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) of the arithmetical hierarchy.
2. For automatic trees of finite height, the isomorphism problem and the first-order theory of $(\mathbb N; +, \times)$ (true arithmetic) are Turing equivalent.

## Depends on

- [Automatic structure](automatic-structure.md)
- [Arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Turing equivalence of predicates](../../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-equivalent-pred.md)
- [Complete theory of a first-order structure](../../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Isomorphism of automatic trees of height at most n lies in Π⁰₂ₙ₋₃](automatic-tree-isomorphism-upper-bound.md)
- [Monotone normal form for Π⁰₂ₙ₋₃ predicates](monotone-normal-form-for-pi-predicates.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The test trees detect the predicate](test-trees-detect-the-predicate.md)
- [The test trees form an automatic forest](test-trees-form-an-automatic-forest.md)
- [Relations definable with infinity and modular quantifiers in automatic structures are computably FA recognizable](definable-relations-in-automatic-structures.md)
- [Prenex transformation preserves equivalence](../../../../Logic/first-order-logic/automated-deduction/prenex-transformation-preserves-equivalence.md)

## Remarks

The source's claims beyond the statement above. For $n = 1$ the isomorphism problem for $\mathcal T_1$ is decidable ([upper bound](automatic-tree-isomorphism-upper-bound.md)). For each $n \ge 2$ the hardness in part 1 comes from one fixed automatic forest $F^n$ of height $n$, obtained from a fixed $\Pi^0_{2n-3}$-complete set: deciding, given $c \in \mathbb N_+$, whether the tree of $F^n$ rooted at the word $a^c$ is isomorphic to its tree rooted at the empty word is $\Pi^0_{2n-3}$-complete (the remark after Theorem 18). For recursive trees, given by Turing machines, the isomorphism problem for trees of height at most $n$ is $\Pi^0_{2n}$-complete for every $n \ge 1$ (Theorem 19), three levels higher than for automatic trees at every height $n \ge 2$.

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 4, pp. 6–14 (trees and the class $\mathcal T_n$, Proposition 7, Lemma 8, the polynomials obtained from Matiyasevich's theorem for the $\Pi^0_1$ predicate in Section 4.1.1, Propositions 14 and 16, and Theorem 18 with its proof and the remark after it), and Section 5, p. 15 (Theorem 19).
