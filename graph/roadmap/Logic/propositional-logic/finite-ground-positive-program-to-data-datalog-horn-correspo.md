# Finite-ground positive program to DATA Datalog/Horn correspondence

This node collects the correspondence between finite ground definite (positive) logic programs and
positive Datalog programs read as propositional Horn clauses.

## Expansion

1. **Datalog encoding.** Construct the corresponding positive Datalog program by assigning a distinct nullary predicate to each ground atom, or by exhibiting a Datalog program whose active-domain grounding gives the original rules. Show that the encoding preserves the heads and bodies, including facts.
2. **Semantics agreement.** Under the atom identification, prove that the least Herbrand model of the definite program, the least fixed point of its immediate-consequence operator $T_P$, and the least model of the corresponding Datalog program coincide. For the active-domain grounding formulation, show that no ground atom uses an argument outside the active domain.
3. **Scope.** The correspondence concerns only rules without negation as failure. Rules with negative body literals are treated by the reduct-based semantics in [Answer set of a ground normal program](../../ComputerScience/databases/datalog/ground-is-answer-set.md), not by the positive Datalog least-model theorem.

## Depends on


- [Datalog programs and the immediate consequence operator](../../ComputerScience/databases/datalog/datalog-programs-and-the-immediate-consequence-operator.md)
- [Normal logic program](logic-programs/normal-logic-program.md)
- [Ground normal rule](../../ComputerScience/programming-language-semantics/effects-modules-and-logic-programming/ground-rule.md)
- [Propositional Horn form of a ground definite program](ground-definite-program-horn-form.md)

## Proof depends on

- [Least model equals least fixpoint for Datalog](../../ComputerScience/databases/datalog/least-model-equals-least-fixpoint-for-datalog.md)

## Sources

- V. Lifschitz, *Twelve definitions of a stable model*, ICLP 2008, LNCS 5366, 37–51, Section 2.1: the least Herbrand model of a definite program (van Emden and Kowalski). <https://www.cs.utexas.edu/~vl/papers/12defs.pdf>
