# Finite satisfiability of FO² with two total preorders is undecidable

Two-variable logic over finite structures with two total preorders and arbitrary unary relations has an undecidable finite satisfiability problem, and so does two-variable logic with two linear orders and one total preorder.

**Theorem (Schwentick and Zeume).** Consider [two-variable logic](two-variable-logic-and-its-counting-extension.md) FO² with equality over finite structures that interpret the distinguished binary symbols as indicated and carry any number of additional unary relations, but no other binary relations. Then finite satisfiability is undecidable

1. for $\mathrm{FO}^2(\precsim_1, \precsim_2)$, two total preorders; and
2. for $\mathrm{FO}^2(\leq_1, \leq_2, \precsim_3)$, two linear orders and one total preorder.

By contrast, the source shows that finite satisfiability of $\mathrm{FO}^2(\leq_1, \precsim_2)$, one linear order and one total preorder, is EXPSPACE-complete, and that with two linear orders and no total preorder it is in EXPSPACE; so it is the second total preorder, or a third order, that causes undecidability. Since a total preorder encodes an equivalence relation, these results sit next to the undecidability of FO² with three equivalence relations (Kieroński and Otto).

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Post correspondence reduces to finite satisfiability of FO² with two total preorders](post-correspondence-reduces-to-finite-satisfiability-of-fo2-with-two-total-preorders.md)
- [Post correspondence reduces to finite satisfiability of FO² with two linear orders and a total preorder](post-correspondence-reduces-to-finite-satisfiability-of-fo2-with-two-linear-orders-and-a-total-preorder.md)

## Sources

- T. Schwentick and T. Zeume, "Two-variable logic with two order relations", *Logical Methods in Computer Science* 8(1), Paper 15, 2012, doi:10.2168/LMCS-8(1:15)2012; read as arXiv:1110.1439v3, <https://arxiv.org/abs/1110.1439v3>: Theorems 4.2 and 4.3 in Section 4.2 ("Undecidable Extensions") of arXiv:1110.1439v3 (finite satisfiability of $\mathrm{FO}^2(\precsim_1, \precsim_2)$ and of $\mathrm{FO}^2(\leq_1, \leq_2, \precsim_3)$ is undecidable) and their proofs.
