# Regularity of the languages of history-deterministic 2-VASS is undecidable

No algorithm decides whether a history-deterministic vector addition system with states of dimension two and without silent transitions has a regular language, in either semantics.

**Theorem.** No algorithm decides, given an $\varepsilon$-free [history-deterministic](history-deterministic-vector-addition-systems.md) $2$-VASS $\mathcal{A}$, whether $L(\mathcal{A})$ is a [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md). This holds in the coverability semantics and in the reachability semantics.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A choice function resolves a VASS exactly when its choices are language-maximal](resolvers-make-language-maximal-choices.md)
- [Boundedness of deterministic two-counter machines is Σ⁰₁-complete](../../../equivalence-of-models/counter-machines/boundedness-of-deterministic-two-counter-machines.md): item 2, undecidability of boundedness from two zero counters.

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2, with the numbering and pages of that version: Section 5.3, pp. 14–15 (Theorem 20 and its proof, in both semantics).
