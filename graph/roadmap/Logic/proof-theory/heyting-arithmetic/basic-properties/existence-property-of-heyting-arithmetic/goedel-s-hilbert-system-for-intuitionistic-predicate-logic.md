# Gödel's Hilbert-type system for intuitionistic predicate logic

Fix a first-order (one-sorted) language $L$, a set $T$ of non-logical axioms of $L$, and a set $\Gamma$ of assumption formulas of $L$ (either possibly empty). *Gödel's Hilbert-type system* defines derivability $\Gamma \vdash_G A$ from $\Gamma$ relative to $T$ in the same way as [Spector's Hilbert-type system for intuitionistic predicate logic](spector-s-hilbert-system-for-intuitionistic-predicate-logic.md), keeping axioms and inference rules PL2, PL3, PL7, PL8, PL9, Q1, Q2, Q3, and Q4, and replacing PL1, PL4, PL5, and PL6 by:

- (PL10) $A \vee A \to A$ and $A \to A \wedge A$;
- (PL11) $A \to A \vee B$ and $A \wedge B \to A$;
- (PL12) $A \vee B \to B \vee A$ and $A \wedge B \to B \wedge A$;
- (PL13) from $A \to B$ infer $C \vee A \to C \vee B$.

## Depends on

- [Spector's Hilbert-type system for intuitionistic predicate logic](spector-s-hilbert-system-for-intuitionistic-predicate-logic.md)

## Proof depends on

None.

## Sources

- A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*, second, corrected edition, ILLC Prepublication Series X-93-05, Institute for Logic, Language and Computation, University of Amsterdam, June 1993, <https://eprints.illc.uva.nl/id/eprint/622/1/X-1993-05.text.pdf>: Chapter I, §1, 1.1.4–1.1.5, p. 4, and 1.1.12, p. 13.
