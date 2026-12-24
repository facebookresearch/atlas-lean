# Halting of deterministic reversible Turing machines is undecidable

There is no algorithm that, given a deterministic reversible Turing machine, decides whether
its run from the blank tape on empty input halts. Reversibility requires at most one incoming
edge at every configuration; the machine need not be well-founded.

## Depends on

- [Reversible Turing machines and their configuration graphs](reversible-machine-configurations.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Supply the effective reversible simulation needed to pass from ordinary single-tape halting
on an input word to halting from the blank tape. The simulation must preserve both halting
and divergence, and reversibility must hold even off the simulated run.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §4.1, Proposition 4.1, p. 7 (attributed there to Lecerf), and Appendix A, p. 16, opening of the proof of Lemma 4.2 (empty input).
