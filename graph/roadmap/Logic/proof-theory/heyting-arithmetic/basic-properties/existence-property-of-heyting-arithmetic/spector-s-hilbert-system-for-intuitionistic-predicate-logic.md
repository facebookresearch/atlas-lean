# Spector's Hilbert-type system for intuitionistic predicate logic

Fix a first-order (one-sorted) language $L$ with individual variables, terms, atomic formulas, logical connectives $\wedge$, $\vee$, $\to$, and $\bot$ (absurdity), and quantifiers $\forall$ and $\exists$, where $\neg A$ abbreviates $A \to \bot$ and $A \leftrightarrow B$ abbreviates $(A \to B) \wedge (B \to A)$. Write $A(t)$ for the result of substituting a term $t$ for the free occurrences of a variable $x$ in $A(x)$ with $t$ free for $x$ in $A$ (identifying formulas up to renaming of bound variables).

Let $T$ be a set of non-logical axioms of $L$ and $\Gamma$ a set of assumption formulas of $L$ (either possibly empty). A deduction of a formula $A$ from $\Gamma$ relative to $T$ in *Spector's Hilbert-type system*, written $\Gamma \vdash_S A$, is a finite sequence (or deduction tree) of formulas ending with $A$ in which each formula is a logical axiom below, an axiom in $T$, an assumption in $\Gamma$, or obtained from earlier formulas by an inference rule below (axioms in $T$ are not counted as assumptions in the variable conditions of Q1 and Q4):

- (PL1) $A \to A$;
- (PL2) from $A$ and $A \to B$ infer $B$;
- (PL3) from $A \to B$ and $B \to C$ infer $A \to C$;
- (PL4) $A \wedge B \to A$, $A \wedge B \to B$, $A \to A \vee B$, and $B \to A \vee B$;
- (PL5) from $A \to C$ and $B \to C$ infer $A \vee B \to C$;
- (PL6) from $A \to B$ and $A \to C$ infer $A \to B \wedge C$;
- (PL7) from $A \wedge B \to C$ infer $A \to (B \to C)$;
- (PL8) from $A \to (B \to C)$ infer $A \wedge B \to C$;
- (PL9) $\bot \to A$;
- (Q1) from $B \to A(x)$ infer $B \to \forall x\, A(x)$, provided $x$ is not free in $B$ and the premise has been derived without using any assumption in $\Gamma$ containing $x$ free;
- (Q2) $\forall x\, A(x) \to A(t)$;
- (Q3) $A(t) \to \exists x\, A(x)$;
- (Q4) from $A(x) \to B$ infer $\exists x\, A(x) \to B$, provided $x$ is not free in $B$ and the premise has been derived without using any assumption in $\Gamma$ containing $x$ free.

## Depends on

No page: the statement is self-contained.

## Proof depends on

None.

## Sources

- A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*, second, corrected edition, ILLC Prepublication Series X-93-05, Institute for Logic, Language and Computation, University of Amsterdam, June 1993, <https://eprints.illc.uva.nl/id/eprint/622/1/X-1993-05.text.pdf>: Chapter I, §1, 1.1.2–1.1.3, pp. 1–4 (axioms and rules of Spector's system, credited there to C. Spector, 1962 (not read; unverified)), 1.1.5, p. 4 (deductions from assumptions as finite sequences or trees), and 1.1.12, p. 13 (addition of non-logical axioms).
