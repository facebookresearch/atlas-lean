# Sénizergues's theorem: equivalence of deterministic pushdown automata is decidable

Unlike general pushdown automata (whose language equivalence problem is undecidable), language equivalence of deterministic pushdown automata is decidable.

**Theorem (Sénizergues, 1997/2001).** Given two deterministic pushdown automata (DPDAs) $M_1$ and $M_2$ over a finite input alphabet $\Sigma$ accepting by final state (recognizing arbitrary deterministic context-free languages; appending a fresh end-marker reduces final-state DPDA equivalence to empty-stack equivalence on prefix-free deterministic context-free languages, retaining $\varepsilon$-transitions), it is decidable whether $L(M_1) = L(M_2)$.

## Depends on

- [Deterministic pushdown automaton](is-deterministic.md)
- [Deterministic context-free language](is-deterministic-context-free.md)

## Proof depends on

None.

## Expansion

Formalize the reduction from general final-state DPDA equivalence to empty-stack equivalence on prefix-free languages via a fresh end-marker and Sénizergues's normalized DPDA form (which retains the necessary silent $\varepsilon$-transitions, since end-marker conversion does not in general eliminate $\varepsilon$-moves) and the semiring of formal series over deterministic configurations. Formalize Sénizergues's deduction system $\mathcal{D}_0$ on pairs of linear combinations of configuration words (using left-derivative decomposition, congruence, and weight-bounded elimination rules), prove its soundness and completeness for language equivalence, and pair the resulting semi-decision procedure for equivalence with brute-force search for a distinguishing word to decide DPDA equivalence.

## Sources

- G. Sénizergues, "L(A)=L(B)? decidability results from complete formal systems", *Theoretical Computer Science* 251(1–2) (2001), 1–166, Section 2.1 ((7), normalization) and Section 9 (Theorems 86 and 87) (conference version: *ICALP 1997*, LNCS 1256, 671–681).
