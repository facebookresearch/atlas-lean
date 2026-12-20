# Transitive local consequence over weakly saturated chains with no uniform contraction bound is undecidable

Let $\mathsf{A}$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains [with no uniform contraction bound](../modal-many-valued-logics/unbounded-noncontractivity.md). The set of pairs $(\Gamma, \varphi)$ of a finite set $\Gamma$ of [many-valued modal formulas](../modal-many-valued-logics/modal-formula.md) and a formula $\varphi$ such that $\varphi$ follows locally from $\Gamma$ in the class $4K_{\mathsf{A}}$ of [transitive safe models](transitive-safe-kripke-models.md) over $\mathsf{A}$, $\Gamma \vdash^l_{4K_{\mathsf{A}}} \varphi$ in the notation of [local consequence](../modal-many-valued-logics/local-consequence.md), is undecidable, and so is the set of pairs with $\Gamma \vdash^l_{\omega 4K_{\mathsf{A}}} \varphi$, for the class $\omega 4K_{\mathsf{A}}$ of the finite models in $4K_{\mathsf{A}}$. Both sets stay undecidable when restricted to the pairs in which $\Gamma \cup \{\varphi\}$ contains no variables other than $p_0$, $p_1$ and $p_2$.

The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number. The page assumes that pairs $(\Gamma, \varphi)$, with $\Gamma$ given as a finite list, are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula, of a finite list of formulas or of a pair is computable from the codes of its parts; and from a number one can compute whether it codes a pair, a list or a formula, which connective, modality or constant forms the formula, and the codes of its parts; a set of pairs is *decidable* when the set of their codes is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source's claims beyond the statement above. The source derives the theorem directly from Proposition 3.9 (p. 7), and its local consequence relates finite sets of formulas (Definition 2.5, p. 5).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [Weak saturation](../modal-many-valued-logics/weakly-saturated.md)
- [Classes with no uniform contraction bound](../modal-many-valued-logics/unbounded-noncontractivity.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Local consequence in many-valued Kripke models](../modal-many-valued-logics/local-consequence.md)
- [Transitive safe many-valued Kripke models](transitive-safe-kripke-models.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Post correspondence reduces to transitive local nonconsequence](pcp-reduces-to-transitive-local-nonconsequence.md)
- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [The Post correspondence problem over two letters with nonempty words is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

The proof reduces the source's numeric form of the Post correspondence problem (Definition 2.8, p. 6), whose undecidability the source cites from Post's paper (reference [24]), through [Proposition 3.9](pcp-reduces-to-transitive-local-nonconsequence.md), whose instances are lists of pairs of positive numbers in a base $s \geq 2$, no two pairs equal. The linked [undecidability of the Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md) is stated for lists of dominoes over a finite alphabet, whose words may be empty and which may repeat a domino, and no page connects the two. The linked [undecidability over two letters with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md), itself a node still to expand, is stated for lists of dominoes over two letters whose words are nonempty, and no page connects it to the numeric problem either. A good expansion adds a page, on a settling source, that states one of:

- the undecidability of the numeric problem of the Proposition 3.9 page: lists of pairs of positive numbers in a base $s \geq 2$, no two pairs equal, with solutions of $k \geq 1$ indices;
- a computable map from lists of dominoes over two letters with [nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md) to those numeric instances, with positive numbers and no two pairs equal, that preserves and reflects solvability, with its word and digit conventions; with the page over two letters, it gives the step.

The page on [global consequence](../modal-many-valued-logics/global-consequence-undecidable.md) asks for the same change of representation.

## Sources

- A. Vidal, "On transitive modal many-valued logics", *Fuzzy Sets and Systems* 407:97–114, 2021, [doi:10.1016/j.fss.2020.01.011](https://doi.org/10.1016/j.fss.2020.01.011); read as [arXiv:1904.01407v1](https://arxiv.org/abs/1904.01407v1), whose numbering and page numbers are used here: Section 2, Definition 2.5, p. 5, and Section 3, Theorem 3.1, p. 7, with its proof from Proposition 3.9, pp. 12–13.
