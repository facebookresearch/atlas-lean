# First-order synthesis with the same-process relation alone is undecidable

The [parameterized synthesis problem](synthesis-problem.md)

$$
\mathrm{Synth}(\mathrm{FO}[\sim],\{0\},\{0\},\mathbb N)
$$

is undecidable. The input is a finite alphabet split between System and Environment and a
first-order sentence with no restriction on the number of variables. Besides equality and
the process-type and action predicates, the sentence has only the same-process relation:
it cannot use order or successor. No algorithm decides for every such input whether some
finite population consisting entirely of mixed processes admits a winning System strategy.
The population size ranges over all natural numbers, including zero.

## Depends on

- [First-order logic on processes and event positions](first-order-specifications.md)
- [The parameterized synthesis problem](synthesis-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Undecidability via the mixed-process vector game](mixed-vector-game-reduction.md)

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Theorem, item 2), citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder,
  *Parameterized synthesis for fragments of first-order logic over data words*, FoSSaCS 2020,
  pp. 97–118, [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1),
  §5, Theorem 17 (not read; unverified).
