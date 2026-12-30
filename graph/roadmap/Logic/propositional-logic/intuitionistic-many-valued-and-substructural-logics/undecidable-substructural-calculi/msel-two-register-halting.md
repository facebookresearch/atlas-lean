# Undecidability of halting for the two-register machines encoded in MSEL

Chaudhuri's Theorem 4 states that no algorithm decides, given a [two-register machine](msel-two-register-machines.md) and an initial configuration $c_0$, whether some finite trace from $c_0$ reaches the distinguished state with both registers zero.

## Depends on

- [Two-register machines with a labelled halt transition](msel-two-register-machines.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The source introduces a finite state diagram, then specifies a relation on configurations in Definition 3. A breakdown needs the effective presentation of that diagram and the connection to two-counter universality for these exact transition and halting conventions. In particular, [two-register programs with a combined test and decrement](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) use a different instruction set.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.2, Definition 3 and Theorem 4, p. 3.
