# The simpler Hilbert's tenth problem reduces to second-order unification

There is a computable function that sends every input of the [simpler Hilbert's tenth problem SHTP](../../first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem.md), a finite system of equations $u = 1$, $u = v + w$ and $u = v \cdot w$ in pairwise distinct variables, to an instance of [second-order unification](higher-order-unification-and-its-order.md) over the constants $a : \alpha$ and $g : \alpha \to \alpha \to \alpha$, consisting of one equation between two terms, such that the system has a solution in the natural numbers if and only if the instance is solvable.

## Depends on

- [The simpler Hilbert's tenth problem SHTP](../../first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem.md)
- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

- [Goldfarb numerals and the equation that characterises them](goldfarb-numerals.md)
- [Second-order equations for elementary Diophantine equations](second-order-equations-for-diophantine-equations.md)

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)*, ACM, 2020, pp. 143–157, read in the authors' open-access copy at <https://www.ps.uni-saarland.de/Publications/documents/SpiesForster_2019_UndecidabilityHOU.pdf>: Section 5, Theorem 5.23 (reduction to systems of second-order equations), Lemma 5.24 (combining two equations into one) and Corollary 5.25. The reduction there starts from systems of equations $x = 1$, $x + y = z$ and $x \cdot y = z$, and the inputs of SHTP are systems of this kind.
