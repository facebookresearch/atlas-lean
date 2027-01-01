# Soundness of Reverse Unit Propagation (RUP) clause addition

If unit propagation on $F \cup \{\neg \ell : \ell \in C\}$ derives a conflict (the empty clause), then $F$ semantically entails $C$, so adding $C$ to $F$ preserves both logical equivalence and satisfiability.

Let $F$ be a finite CNF formula and let $C$ be a propositional clause (a finite set of literals, not tautological). Denote by $\overline{C} = \{\{\bar{\ell}\} : \ell \in C\}$ the set of unit clauses negating every literal of $C$. Recall that $C$ satisfies the *Reverse Unit Propagation* (RUP, or asymmetric tautology AT) property with respect to $F$, written $F \vdash_1 C$, if iterative unit propagation on $F \cup \overline{C}$ derives the empty clause $\bot$.

**Theorem (Goldberg–Novikov; Wetzler–Heule–Hunt).** If $F \vdash_1 C$, then $F \models C$: every truth assignment $\alpha$ that satisfies $F$ also satisfies $C$. Consequently, $F$ and $F \cup \{C\}$ have the exact same set of satisfying truth assignments (logical equivalence) and are equisatisfiable.

**Proof.** Suppose for contradiction that there exists a truth assignment $\alpha$ satisfying $F$ while falsifying $C$. Because $\alpha$ falsifies every literal $\ell \in C$, $\alpha$ satisfies every unit clause $\{\bar{\ell}\} \in \overline{C}$, so $\alpha$ satisfies the entire formula $F \cup \overline{C}$. By soundness of unit propagation, every unit literal derived during unit propagation on $F \cup \overline{C}$ must be satisfied by $\alpha$, and every reduced clause must remain satisfied by $\alpha$; hence unit propagation on $F \cup \overline{C}$ cannot derive the empty clause $\bot$, contradicting $F \vdash_1 C$.

## Depends on

- [Reverse unit propagation (RUP)](../../../../propositional-logic/proof-certificates/is-rup.md)
- [Logical equivalence of CNF formulas](../../../../propositional-logic/proof-certificates/logically-equivalent.md)
- [Satisfiability equivalence of CNF formulas](../../../../propositional-logic/proof-certificates/sat-equivalent.md)
- [Satisfiability of a CNF formula](../../../../propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnfsat.md)
- [Soundness of unit-propagation conflicts](../../../../propositional-logic/dpll-algorithm/soundness-of-unit-propagation-conflicts/not-cnf-sat-of-up-conflict.md)

## Proof depends on

- [Soundness of unit-propagation conflicts](../../../../propositional-logic/dpll-algorithm/soundness-of-unit-propagation-conflicts/not-cnf-sat-of-up-conflict.md)
- [RUP in terms of conflict derivations](../../../../propositional-logic/proof-certificates/is-rup-iff-up-conflict.md)

## Sources

- E. Goldberg and Y. Novikov, "Verification of proofs of unsatisfiability for CNF formulas", in *Design, Automation and Test in Europe (DATE 2003)*, IEEE, 2003, pp. 886–891, [doi:10.1109/DATE.2003.1253718](https://doi.org/10.1109/DATE.2003.1253718) (Section 2: RUP check soundness via unit propagation).
- N. Wetzler, M. J. H. Heule, and W. A. Hunt Jr., "DRAT-trim: efficient checking and trimming using expressive clausal proofs", in *SAT 2014*, LNCS 8561, Springer, 2014, pp. 422–429, [doi:10.1007/978-3-319-09284-3_31](https://doi.org/10.1007/978-3-319-09284-3_31) (Section 2: AT/RUP soundness).
