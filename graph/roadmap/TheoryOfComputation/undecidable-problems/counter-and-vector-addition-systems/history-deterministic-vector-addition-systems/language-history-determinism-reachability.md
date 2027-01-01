# Whether a VASS language is HD-VASS recognizable is undecidable in the reachability semantics

In the reachability semantics no algorithm decides whether the language of a vector addition system with states is also the language of a history-deterministic one without silent transitions.

**Theorem.** No algorithm decides, given an $\varepsilon$-free [VASS](history-deterministic-vector-addition-systems.md) $\mathcal{A}$, whether its language in the reachability semantics is recognized, in the reachability semantics, by some $\varepsilon$-free history-deterministic VASS of some dimension.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The language of words a^n b^m with m ≤ n is not HD-VASS recognizable in the reachability semantics](a-n-b-at-most-n-is-not-hd-in-reachability.md)

## Expansion

A good expansion links, under Proof depends on, a page stating that no algorithm decides whether the language of a VASS in the reachability semantics contains every word, written from a source that proves it (the source cites Theorem 10 of Valk and Vidal-Naquet for it).

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2, with the numbering and pages of that version: Section 2, p. 4 (the class of languages of $\varepsilon$-free history-deterministic VASS in the reachability semantics), and Section 5.2, p. 14 (Theorem 18 and its proof, which cites Theorem 10 of Valk and Vidal-Naquet for universality).
