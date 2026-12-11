# Tape boundedness on empty input is undecidable

Given a deterministic single-tape Turing machine $M$, start it on empty input, with every tape
cell blank. Write $M\in\mathrm{BoundTape}$ if there exists an integer $K$ such that the head
visits at most $K$ distinct tape cells during the entire run. The bound may depend on $M$ and is
not supplied as input. A run need not halt to satisfy this condition: it may stay in a finite
segment forever.

No algorithm decides, from a finite description of $M$, whether $M\in\mathrm{BoundTape}$.

The reduction starts with the halting problem on a blank tape. The usual machine-and-input
instance can be started on a blank tape by first writing the given input. From a blank-tape
machine, construct a simulator that keeps its entire computation history, appending a
configuration at each simulated step. A halting computation leaves a finite history; an infinite
computation writes an unbounded history, even when the simulated machine repeatedly visits the
same configurations.

## Depends on

- [The machine of a single-tape code](../../../../turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5 (the decision problem); full version, Appendix A.7, Lemma 39.
