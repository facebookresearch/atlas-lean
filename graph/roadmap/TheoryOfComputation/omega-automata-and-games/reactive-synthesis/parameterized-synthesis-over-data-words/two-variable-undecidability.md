# Two-variable synthesis with order and successor is undecidable

The [parameterized synthesis problem](synthesis-problem.md)

$$
\mathrm{Synth}(\mathrm{FO}^2[\sim, <, +1],\{0\},\{0\},\mathbb N)
$$

is undecidable. Given a finite alphabet split between System and Environment and a sentence
using at most two variable names, no algorithm decides in general whether System has a
winning strategy for some finite number of mixed processes, possibly zero, with no processes
controlled by just one player. The sentence may test process types, actions and equality,
compare process identities, and use both order and successor on positions.

## Depends on

- [First-order logic on processes and event positions](first-order-specifications.md)
- [The parameterized synthesis problem](synthesis-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter reduction using repeating values](repeating-values-reduction.md)

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Theorem, item 1), citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder,
  *Parameterized synthesis for fragments of first-order logic over data words*, FoSSaCS 2020,
  pp. 97–118, [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1),
  §3, Theorem 5 (not read; unverified).
