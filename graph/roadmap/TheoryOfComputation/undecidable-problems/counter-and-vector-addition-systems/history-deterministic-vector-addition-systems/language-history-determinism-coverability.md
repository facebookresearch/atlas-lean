# Whether a VASS language is HD-VASS recognizable is undecidable in the coverability semantics

In the coverability semantics no algorithm decides whether the language of a vector addition system with states is also the language of a history-deterministic one without silent transitions, even when the given system is three-dimensional and has no silent transitions.

**Theorem.** No algorithm decides, given an $\varepsilon$-free [VASS](history-deterministic-vector-addition-systems.md) $\mathcal{A}$, whether its language in the coverability semantics is recognized, in the coverability semantics, by some $\varepsilon$-free history-deterministic VASS of some dimension. This holds already for $\varepsilon$-free $3$-VASS $\mathcal{A}$.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Dickson's lemma for finite products of well-quasi-orders](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Expansion

A good expansion adds a page, from a source whose refereed text proves it, for the closure of the languages of $\varepsilon$-free history-deterministic VASS under finite unions in the coverability semantics.

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2, with the numbering and pages of that version: Section 2, p. 4 (the class of languages of $\varepsilon$-free history-deterministic VASS in the coverability semantics), and Section 5.2, pp. 12–13 (Theorem 17 and its proof).
