# Distributed LTL synthesis for two processes with private inputs is undecidable

The environment supplies two independent Boolean inputs $u$ and $v$ at each round. One process reads only $u$ and writes $y$; the other reads only $v$ and writes $z$. Neither reads the other’s signals. The two synchronous processes may have different implementations. A finite-state implementation produces its output from its current state, then updates its state on its own input.

Given an LTL formula over $u,v,y,z$, no algorithm decides whether the two processes have implementations for which **every** infinite input pair produces a trace satisfying the formula. This is the parallel architecture $A_0$, not a pipeline in which one process reads the other’s output.

## Proof sketch

In the Pnueli–Rosner reduction recalled by Ehlers and Finkbeiner, a formula for a machine makes each process start outputting binary encodings of successive configurations when its private input first becomes true. The formula is realizable exactly when the machine halts.

## Depends on

- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)
- [Moore machine](../../../regular-languages/automata-and-expressions/sequential-transducers-mealy-and-moore-machines/moore-machine.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- A. Pnueli and R. Rosner, [“Distributed reactive systems are hard to synthesize”](https://doi.org/10.1109/FSCS.1990.89597), *FOCS 1990*, 746–757.
- R. Ehlers and B. Finkbeiner, [“Symmetric Synthesis”](https://doi.org/10.4230/LIPIcs.FSTTCS.2017.26), *FSTTCS 2017*, §§2 and 6, Fig. 2 (left) and Lemma 12 (the Pnueli–Rosner architecture).
- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §4.2, reference [34].
