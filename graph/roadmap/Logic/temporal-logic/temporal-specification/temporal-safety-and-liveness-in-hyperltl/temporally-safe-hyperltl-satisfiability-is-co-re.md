# Satisfiability of temporally safe HyperLTL is co-recursively enumerable

The set of satisfiable temporal safety HyperLTL formulas is co-recursively enumerable, by a translation into first-order logic.

**Proposition (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** The satisfiability problem for [temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md), whether a given closed temporal safety HyperLTL formula is satisfied by some nonempty set of traces, is in [$\Pi^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md): it is [co-recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md).

## Depends on

- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Soundness and completeness of first-order natural deduction](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)

## Proof sketch

Translate the quantifier-free safety body effectively to a finite safety automaton over letters carrying the propositions of each trace variable. Use a first-order structure with a nonempty trace sort, a time sort with an initial point and a serial successor relation, and predicates $P_a(x,i)$ for the trace letters. Predicates $\mathit{State}_q(x_1,\ldots,x_n,i)$ annotate a candidate run for each tuple. Keep the trace quantifier prefix. At its matrix require the initial automaton state and require, for every annotated state and every successor time point, a compatible letter transition to an annotated state there. Only tuples for which the quantified matrix must hold need a run.

For a HyperLTL model, use ordinary natural time and annotate accepting tuples with one accepting run each. Conversely, fix one infinite successor chain from the initial point in a first-order model. The time points need not be distinct. Pull every trace element back along that same chain, and project the resulting elements to their trace words. For any tuple satisfying the first-order matrix, follow its annotated states along the chain to obtain an accepting run; several annotations do not cause a problem because the transition clause applies to each. Induction back through the prefix transfers the matrix property to the trace set: every trace word has a representative for universal choices, and witnesses for existential choices project to trace words. No clause tests whether two trace elements are identical. Thus the translation is equisatisfiable. By first-order soundness and completeness one can enumerate proofs of a contradiction from its translation, semideciding unsatisfiability.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", in *37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, ACM, 2022, Article 56, pp. 1–13, doi:10.1145/3531130.3533369; read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1>: Definition 3.8 (safety automata) and Proposition 3.9 with its proof in §3.2 and Appendix A.
