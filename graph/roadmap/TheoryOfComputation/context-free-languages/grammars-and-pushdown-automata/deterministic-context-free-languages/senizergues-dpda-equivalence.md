# Sénizergues's theorem: equivalence of deterministic pushdown automata is decidable

Unlike general pushdown automata (whose language equivalence problem is undecidable), language equivalence of deterministic pushdown automata is decidable.

**Theorem (Sénizergues, 1997/2001).** Given two deterministic pushdown automata (DPDAs) $M_1$ and $M_2$ over a finite input alphabet $\Sigma$ accepting by final state (recognizing arbitrary deterministic context-free languages; empty-stack DPDA equivalence on prefix-free deterministic context-free languages reduces to and from this via an end-marker), it is decidable whether $L(M_1) = L(M_2)$.

## Depends on

- [Deterministic pushdown automaton](is-deterministic.md)
- [Deterministic context-free language](is-deterministic-context-free.md)

## Proof depends on

- [Deterministic pushdown automaton](is-deterministic.md)
- [Deterministic context-free language](is-deterministic-context-free.md)

## Expansion

Define deterministic pushdown automata (DPDAs), normalized/real-time strict deterministic grammars, and the semiring of formal series over deterministic configurations. Formalize Sénizergues's deduction system $\mathcal{D}_0$ on pairs of linear combinations of configuration words (using left-derivative decomposition, congruence, and weight-bounded elimination rules), prove its soundness and completeness for language equivalence, and prove that the semi-decision procedure for equivalence (enumerating proofs in $\mathcal{D}_0$ via Stirling's or Sénizergues's termination measure) pairs with the semi-decision procedure for non-equivalence (enumerating distinguishing words) to decide DPDA equivalence.

## Sources

- G. Sénizergues, "L(A)=L(B)? decidability results from complete formal systems", *Theoretical Computer Science* 251(1–2) (2001), 1–166 (conference version: *ICALP 1997*, LNCS 1256, 671–681).
