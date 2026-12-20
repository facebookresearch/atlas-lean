# Satisfiability of ∀∃ HyperCTL* is undecidable

Satisfiability of HyperCTL* is undecidable already for formulas with one universal followed by one existential path quantifier, while the $\exists^*\forall^*$ fragment is decidable.

**Theorem (Coenen, Finkbeiner, Hahn and Hofmann).** The satisfiability problem for [HyperCTL*](../hyperctl-star.md) formulas in the $\forall\exists$ fragment is undecidable: there is no algorithm that decides, for a HyperCTL* formula whose path quantifier prefix is $\forall\pi\,\exists\pi'$, whether some tree satisfies it, where trees are rooted $AP$-labelled trees in which every node has a child (Section 2.1 of the source) and $\exists\pi$ at position $i$ ranges over the paths of the tree that agree up to position $i$ with the most recently quantified path, the root path at the start (Definition 3.5 of the source). The condition that every node has a child is implicit in the source, whose paths are infinite sequences of nodes each the parent of the next: Section 2.1 only asks for an infinite set of nodes with a common root, which a root with infinitely many leaf children satisfies, and such a tree has no infinite path, so it satisfies every formula that starts with $\forall\pi$. With the condition every finite path extends to an infinite one, so a tree has paths, as the reduction from Finkbeiner and Hahn's HyperLTL satisfiability problem, which asks for a nonempty set of traces, requires.

This sharpens the undecidability of general HyperCTL* satisfiability. The $\exists^*\forall^*$ fragment of HyperCTL* has decidable satisfiability (Theorem 4.7 of the source).

## Depends on

- [HyperCTL*](../hyperctl-star.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of ∀∃ HyperLTL is undecidable](satisfiability-of-forall-exists-hyperltl.md)

## Expansion

- Prove that satisfiability of HyperLTL formulas with a $\forall\exists$ trace quantifier prefix is undecidable even when models are restricted to the path sets of trees in which every node has a child (not covered in Coenen, Finkbeiner, Hahn and Hofmann (2019), proof of Theorem 4.8).

## Sources

- N. Coenen, B. Finkbeiner, C. Hahn and J. Hofmann, "The hierarchy of hyperlogics", in *34th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2019)*, IEEE, 2019, pp. 1–13, doi:10.1109/LICS.2019.8785713; read as arXiv:2005.05934v1, <https://arxiv.org/abs/2005.05934v1>: Theorem 4.8 of arXiv:2005.05934v1, whose proof recalls the undecidability of $\forall\exists$ HyperLTL satisfiability from Finkbeiner and Hahn.
