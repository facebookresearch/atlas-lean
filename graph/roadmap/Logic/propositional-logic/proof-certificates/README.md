# Proof certificates

## RUP and RAT conventions

A CNF formula $F$ is a finite set of clauses, a clause a finite set of literals. A *unit clause* has one literal. *Unit clause
propagation* on a formula repeatedly takes a unit clause $(l)$ and removes every occurrence of $\bar l$ from the other clauses; it stops
when nothing changes or when some clause becomes empty, a [*conflict*](../dpll-algorithm/soundness-of-unit-propagation-conflicts/upconflict.md). For a clause $C$, $\bar C$ is the conjunction of the negations of
its literals.

- $C$ is an *asymmetric tautology* (AT) with respect to $F$, also called a *reverse unit propagation* (RUP) clause, if unit clause
  propagation on $F \wedge \bar C$ reaches a conflict.
- For clauses $C \ni l$ and $D \ni \bar l$, the [*resolvent*](../resolution/resolvent.md) on $l$ is $C \otimes_l D = (C \setminus \{l\}) \cup (D \setminus \{\bar l\})$.
- $C$ is a *resolution asymmetric tautology* (RAT) on $l \in C$ with respect to $F$ if for every $D \in F$ with $\bar l \in D$ the resolvent
  $C \otimes_l D$ is AT with respect to $F$. The LRAT checker tests the equivalent condition that $C \cup (D \setminus \{\bar l\})$ is AT with
  respect to $F$.
- Formulas are *logically equivalent* if they have the same models, and *satisfiability-equivalent* if both are [satisfiable](../normal-forms-and-cnf-transformations/conjunctive-normal-form/cnfsat.md) or
  both are unsatisfiable.

## Statements

- [Translation to the standard CNF format](to-std.md)
- [Translation to the standard CNF format preserves satisfaction](to-std-eval.md)
- [Accepted LRAT proofs refute CNF formulas](accepted-lrat-proofs-refute-cnf-formulas.md)
- [Every unsatisfiable CNF has an LRAT refutation](every-unsatisfiable-cnf-has-an-lrat-refutation.md)
- [LRAT addition steps certify RUP and RAT clauses](lrat-addition-steps-certify-rup-and-rat-clauses.md)
- [Interpolants from resolution refutations](interpolants-from-resolution-refutations.md)
- [Reverse unit propagation (RUP)](is-rup.md)
- [RUP in terms of conflict derivations](is-rup-iff-up-conflict.md)
- [Resolution asymmetric tautology on a pivot](is-rat.md)
- [Pivoted RAT in terms of resolvents](is-rat-iff-resolvent.md)
- [Logical equivalence of CNF formulas](logically-equivalent.md)
- [Logical equivalence via assignments](logically-equivalent-iff.md)
- [Satisfiability equivalence of CNF formulas](sat-equivalent.md)
- [Satisfiability equivalence via satisfiability](sat-equivalent-iff.md)
- [The LRAT RAT condition retaining the pivot](is-rat-iff-checker.md)
- [Gate](gate.md)
- [Circuit](circuit.md)
- [Size](size.md)
- [Eval At](eval-at.md)
- [Eval](eval.md)
- [Storage Size](storage-size.md)
- [Input Vars](input-vars.md)
- [Gate Of](gate-of.md)
- [Extract With](extract-with.md)
- [Extract](extract.md)
- [Leaf Literal Count](leaf-literal-count.md)
- [Storage Size extract With le](storage-size-extract-with-le.md)
- [Storage Size extract le](storage-size-extract-le.md)
- [Input Vars extract subset](input-vars-extract-subset.md)
- [Extract correct](extract-correct.md)
- [Extract spec](extract-spec.md)

## Sources

- L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann and P. Schneider-Kamp, "Efficient certified RAT verification", *CADE 2017*, LNCS 10395, Springer, 2017, <http://www.cs.cmu.edu/~mheule/publications/lrat.pdf>: Section 2 (unit clause propagation, AT and RAT).
- M. Järvisalo, M. J. H. Heule and A. Biere, "Inprocessing rules", *IJCAR 2012*, LNCS 7364, Springer, 2012, <http://fmv.jku.at/papers/JarvisaloHeuleBiere-IJCAR12.pdf>: Section 2 (resolvents, logical and satisfiability equivalence) and Definition 3 (the resolution variant RP of a property P, giving RAT).
