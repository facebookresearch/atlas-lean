# Inclusion between history-deterministic 2-VASS encodes halting in the reachability semantics

From a two-counter machine whose counters are both $0$ whenever it halts, one can compute two history-deterministic $2$-VASS $\mathcal{A}$ and $\mathcal{B}$ such that, in the reachability semantics, $L(\mathcal{A}) \subseteq L(\mathcal{B})$ exactly when the machine never halts.

**Theorem.** Let $P$ be a [deterministic two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with an initial label $s$ and a label $h$ such that $s$, $h$ and every label to which an instruction of $P$ moves are labels of instructions of $P$, let the *run* of $P$ be its sequence of steps from the configuration $\langle s, 0, 0 \rangle$, which is then infinite, and assume that both registers of $P$ are $0$ whenever its run reaches a configuration with label $h$. There is a computable map sending such $P$, $s$ and $h$, given by their finite descriptions, to two $\varepsilon$-free $2$-VASS $\mathcal{A}$ and $\mathcal{B}$ over a common alphabet that are [history-deterministic](history-deterministic-vector-addition-systems.md) in the reachability semantics and whose languages in the reachability semantics satisfy $L(\mathcal{A}) \subseteq L(\mathcal{B})$ if and only if the run of $P$ never reaches a configuration with label $h$.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A choice function resolves a VASS exactly when its choices are language-maximal](resolvers-make-language-maximal-choices.md) (the history-determinism of both systems)

## Expansion

A good expansion adds pages, each with its proof reviewed, for the language accepted from a configuration of an accepting sink that may lower one counter by one per letter, for each of the two directions of the equivalence, and for the history-determinism of the two systems in the reachability semantics.

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18: Section 5, p. 18:10 (Definition 12, and the assumption that both counters are $0$ when the machine terminates), and Section 5.1, pp. 18:11–18:12 (Lemma 14 with its proof and Figure 5, and the remark after it that the construction also serves the reachability semantics); the same passages are in arXiv:2305.01981v2, pp. 10–12. The source supplies the construction and its proof in the coverability semantics; the reachability-semantics version, with sinks that may also lower one counter by one per letter, is derived here.
