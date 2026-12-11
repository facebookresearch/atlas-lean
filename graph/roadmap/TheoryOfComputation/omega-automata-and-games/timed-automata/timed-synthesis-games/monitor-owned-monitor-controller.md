# Synthesizing Monitor's controller for its own one-clock condition is undecidable

Given finite player alphabets and a nondeterministic one-clock Büchi automaton for **Monitor's** winning set, it is undecidable whether Monitor has a winning controller. The controller reads Timer's letters at their nondecreasing rational timestamps and answers each with a letter. It is a deterministic timed automaton with outputs and may have any finite number of clocks. It must force acceptance for every sequence of Timer moves.

## Proof idea

In the reduction of Lasota, Lehaut, Parreaux and Piórkowski, Timer supplies the input word of a given one-clock automaton and Monitor has only one possible reply. If the automaton accepts every infinite timed word, the controller that always emits this reply wins. If some word is rejected, Timer can supply it regardless of the controller.

## Depends on

- [Controllers in Timer–Monitor games](timer-monitor-controllers.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of universality for one-clock timed Büchi automata](../decision-problems-for-timed-languages/universality-of-one-clock-timed-automata-with-si.md) (the infinite-word case, with the synthesis paper's timestamp convention).

## Sources

- S. Lasota, M. Lehaut, J. Parreaux and R. Piórkowski, [“One-Clock Synthesis Problems”](https://doi.org/10.4230/LIPIcs.STACS.2026.64), STACS 2026, §3, Theorem 4(2) and its proof; Theorem 13(2) in [arXiv:2601.04902v1](https://arxiv.org/abs/2601.04902v1).
