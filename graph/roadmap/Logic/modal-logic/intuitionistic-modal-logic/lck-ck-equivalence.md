# Soundness and completeness of LCK for CK theorems

For every formula $A$ of the full language $\mathcal L$, the following are equivalent:

1. The sequent $\Rightarrow A$ with empty antecedent has a cut-free LCK derivation.
2. $\varnothing\vdash_{\mathrm{CK}} A$, that is, the Hilbert system for CK derives $A$ without assumptions or additional axioms.

The implication from 1 to 2 is soundness and the reverse implication is completeness. Neither direction requires $A$ to be diamond-free.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Cut-free derivations in LCK](lck-derivations.md)
- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)

## Proof depends on

- [Natural deduction for intuitionistic propositional logic](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/natural-deduction-for-intuitionistic-propositional-logic.md)

## Expansion

Separate the interpretation of sequents with hypotheses from the empty-antecedent comparison. For soundness, account for the restriction of Hilbert necessitation to theorems. For completeness, account for the Hilbert axiom instances and for the simulation of modus ponens without leaving a cut in the resulting tree. Include the admissibility results needed for that simulation.

## Sources

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Figure 3 (p. 286) and Theorem 5 (p. 287) (not read; unverified).
