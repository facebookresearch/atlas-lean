# Inclusion between history-deterministic 2-VASS encodes the halting of a two-counter machine

From a two-counter machine one can compute two history-deterministic $2$-VASS $\mathcal{A}$ and $\mathcal{B}$ such that $L(\mathcal{A}) \subseteq L(\mathcal{B})$ exactly when the machine never halts.

**Theorem.** Let $P$ be a [deterministic two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with an initial label $s$ and a label $h$ such that $s$, $h$ and every label to which an instruction of $P$ moves are labels of instructions of $P$, and let the *run* of $P$ be its sequence of steps from the configuration $\langle s, 0, 0 \rangle$, which is then infinite. From $P$, $s$ and $h$ one can compute two $\varepsilon$-free $2$-VASS $\mathcal{A}$ and $\mathcal{B}$ over a common alphabet that are [history-deterministic](history-deterministic-vector-addition-systems.md) in the coverability semantics and whose languages in the coverability semantics satisfy $L(\mathcal{A}) \subseteq L(\mathcal{B})$ if and only if the run of $P$ never reaches a configuration with label $h$. If both registers of $P$ are $0$ whenever its run reaches label $h$, one can also compute from $P$, $s$ and $h$ two $\varepsilon$-free $2$-VASS that are history-deterministic in the reachability semantics and whose languages in the reachability semantics satisfy the same equivalence.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A choice function resolves a VASS exactly when its choices are language-maximal](resolvers-make-language-maximal-choices.md)

## Expansion

A good expansion adds a page for the reachability-semantics statement, proved with sinks that may also lower one counter by one per letter, from a source that proves it or with its proof reviewed.

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2, with the numbering and pages of that version: Section 5, p. 10 (Definition 12, two-counter Minsky machines with increment, decrement and zero-test operations, their unique run from the configuration with both counters $0$, termination, and the assumption that both counters are $0$ when the machine terminates), and Section 5.1, pp. 11–12 (Lemma 14 with its proof and Figure 5, and the remark after it that the construction serves both semantics). The source supplies the construction and its proof in the coverability semantics; the reachability-semantics version, with sinks that may also lower one counter by one per letter, is derived here.
