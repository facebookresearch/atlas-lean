# Decidability of finitely axiomatized normal bimodal logics is undecidable

No algorithm decides, given a bimodal formula $\chi$, whether the normal bimodal logic $\mathbf K_2 \oplus \chi$ is decidable: the set of codes of the bimodal formulas $\chi$ such that $\mathbf K_2 \oplus \chi$ is decidable is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here formulas and $\mathbf K_2 \oplus \chi$, the least normal bimodal logic containing $\chi$, are as for [normal polymodal logics](../completeness-undecidability/normal-polymodal-logic.md) in a signature of two boxes; a finite set of axioms can be joined into one formula, so the problem is that of finitely axiomatized normal bimodal logics given by a finite axiomatization. A logic is *decidable* when the set of codes of its members is decidable by a multi-stack machine. The page assumes that the propositional variables are $p_0, p_1, \dots$, one for each natural number, and that bimodal formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states, in the proof of Theorem 58: "By the Simulation Theorem and the fact that these properties are undecidable for bimodal logics. That they are undecidable for bimodal logic we will show now. Local decidability is undecidable by Theorem 55 and Proposition 57, likewise tabularity." (Kracht and Wolter, p. 42), where Theorem 58 concerns properties "undecidable for finitely axiomatizable monomodal logics on the basis of a finite axiomatization" and its first item is "local decidability" (p. 42). The page states the bimodal case for decidability; the cases for [tabularity](tabularity-of-bimodal-logics-is-undecidable.md) and [the finite model property](fmp-of-bimodal-logics-is-undecidable.md) are separate pages.

The page adds the reading of "local decidability" as decidability of membership in the logic, the formulation by one axiom, and the assumptions on the variables and the coding.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Having a decidable word problem is undecidable for Thue processes over two letters](decidable-word-problem-is-undecidable-for-thue-processes.md)
- [The bimodal logic of a Thue process](bimodal-logic-of-a-thue-process.md)
- [The bimodal logic of a Thue process is decidable exactly when its word problem is](logic-of-a-thue-process-decidable-iff-word-problem.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §12, Theorem 58 and its proof, p. 42.
