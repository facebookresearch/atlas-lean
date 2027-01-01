# History-determinism and regularity of two-dimensional VASS are undecidable

For vector addition systems with states of dimension two, no algorithm tells whether a system is history-deterministic, whether one history-deterministic system includes another, or whether a history-deterministic system has a regular language, and for systems of any dimension no algorithm tells whether some history-deterministic system without silent transitions has the same language.

**Theorem.** For [history-deterministic vector addition systems](history-deterministic-vector-addition-systems.md), in the coverability semantics and in the reachability semantics alike:

1. no algorithm decides of a given $2$-VASS whether it is history-deterministic;
2. no algorithm decides, for history-deterministic $2$-VASS $\mathcal{A}$ and $\mathcal{B}$, whether $L(\mathcal{A}) \subseteq L(\mathcal{B})$;
3. no algorithm decides whether the language of a given history-deterministic $2$-VASS is regular;
4. no algorithm decides whether the language of a given VASS is recognized by some $\varepsilon$-free history-deterministic VASS of some dimension, in the same semantics.

All four hold for $\varepsilon$-free systems and for systems that may have silent transitions.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Inclusion between history-deterministic 2-VASS encodes halting in the coverability semantics](hd-two-vass-inclusion-encodes-halting-coverability.md)
- [Inclusion between history-deterministic 2-VASS encodes halting in the reachability semantics](hd-two-vass-inclusion-encodes-halting-reachability.md)
- [A choice function resolves a VASS exactly when its choices are language-maximal](resolvers-make-language-maximal-choices.md)
- [Whether a VASS language is HD-VASS recognizable is undecidable in the coverability semantics](language-history-determinism-coverability.md)
- [Whether a VASS language is HD-VASS recognizable is undecidable in the reachability semantics](language-history-determinism-reachability.md)
- [Regularity of the languages of history-deterministic 2-VASS is undecidable](regularity-of-hd-two-vass-languages.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Remarks

The source's claims beyond the statement above. In the coverability semantics dimension two is the threshold: for an $\varepsilon$-free history-deterministic $1$-VASS $\mathcal{A}$, the inclusion $L(\mathcal{B}) \subseteq L(\mathcal{A})$ is decidable for every $\varepsilon$-free VASS $\mathcal{B}$ of any dimension (Theorem 11), and whether $L(\mathcal{A})$ is regular is decidable in exponential space (Theorem 19).

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2, with the numbering and pages of that version: Section 5, p. 10 (Theorem 11, and the remark that undecidability for $\varepsilon$-free systems carries over to systems with silent transitions), Theorems 15 and 16 with the proof of Theorem 16, p. 12, Theorems 17 and 18, pp. 12–14, and Theorems 19 and 20, pp. 14–15.
