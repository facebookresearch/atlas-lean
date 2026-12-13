# Synchronizability of deterministic one-counter automata is undecidable

Whether some word synchronizes a real-time deterministic one-counter automaton is undecidable in each of the empty, same and arbitrary stack models, and hence so is the synchronizability of real-time deterministic pushdown automata.

**Theorem.** For each of the empty, same and arbitrary stack models of [synchronizing words](synchronizing-words-of-pushdown-automata.md), there is no algorithm that decides, given a real-time [deterministic one-counter automaton](real-time-deterministic-pushdown-automata.md) $M$, whether some word synchronizes $M$ in that model: Sync-DCA-Empty, Sync-DCA-Same and Sync-DCA-Arb are undecidable. As every deterministic one-counter automaton is a deterministic pushdown automaton, Sync-DPDA-Empty, Sync-DPDA-Same and Sync-DPDA-Arb are undecidable too.

## Remarks

The source's claims beyond the statement above. For deterministic partially blind one-counter automata (DPBCA, Section 4), Theorem 7: "The problems Sync-DPBCA-Empty, Sync-DPBCA-Same, and Sync-DPBCA-Arb are decidable." For $n$-turn synchronizing words, synchronizing words whose run from every state consists of at most $n + 1$ strokes, a stroke being a part of a run in which no transition decreases the stack height, or one in which none increases it (Section 5, Definition 8 and the paragraph before it), Theorem 12: "1-Turn-Sync-DPDA-Empty, 1-Turn-Sync-DPDA-Same, and 1-Turn-Sync-DPDA-Arb are undecidable."; Theorem 13: "The problem 0-Turn-Sync-DPDA-Same is undecidable."; Theorem 17: "1-Turn-Sync-DCA-Empty, 1-Turn-Sync-DCA-Same, and 1-Turn-Sync-DCA-Arb in PSPACE.", followed by "Notice that PSPACE-hardness is inherited from corresponding results for visibly counter automata, as obtained in [16]."

## Depends on

- [Synchronizing words of real-time deterministic pushdown automata](synchronizing-words-of-pushdown-automata.md)
- [Real-time deterministic pushdown and one-counter automata](real-time-deterministic-pushdown-automata.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- H. Fernau, P. Wolf and T. Yamakami, "Synchronizing deterministic push-down automata can be really hard", *Information and Computation* 295, 2023, article 105089, doi:[10.1016/j.ic.2023.105089](https://doi.org/10.1016/j.ic.2023.105089); read as arXiv:2005.01381v3, whose numbering is used here: Section 2 (DPDAs, DCAs, the three stack models and Definition 1), Theorem 5 with its proof, a reduction from the intersection nonemptiness of two real-time DCAs (pp. 5–6), Corollary 6 (p. 6), Theorem 7 (p. 6), Definition 8 (p. 7), and Theorems 12, 13 (p. 9) and 17 (p. 10).
