# Two-counter reduction using repeating values

The halting problem for two-counter machines reduces to the
[synthesis problem](synthesis-problem.md)

$$
\mathrm{Synth}(\mathrm{FO}^2[\sim, <, +1],\{0\},\{0\},\mathbb N).
$$

The reduction adapts the counter encoding of Figueira and Praveen for games of repeating
values to asynchronous executions. The tests on encoded runs use just two variable names.

## Depends on

- [First-order logic on processes and event positions](first-order-specifications.md)
- [The parameterized synthesis problem](synthesis-problem.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof depends on

- [Compatible and fair executions of a System strategy](fair-executions.md)

## Informally uses

- [The logic of repeating values and its games](../../infinite-state-games/games-of-repeating-values/logic-of-repeating-values-and-its-games.md)

## Expansion

Which initial counter values and halting condition does the repeating-values encoding use?
Does it start with both counters at zero, as in the linked universality result, or is a
separate reduction between machine conventions needed?

Separate the counter encoding from the change of play convention. Identify the fragment and
run tests used in the reduction: compare the counter encodings for
[past obligations](../../infinite-state-games/games-of-repeating-values/games-of-repeating-values-with-past-obligations.md)
and for [single-sided future obligations](../../infinite-state-games/games-of-repeating-values/single-sided-future-games-of-repeating-values-are-undecidable.md).
Then give the effective construction of the split alphabet and two-variable sentence, and
check both directions of the simulation with arbitrary Environment events and the finite
and infinite fairness clauses. The construction must account for a finite population of
mixed processes whose size is not fixed in advance.

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Expansion, item 1, including the attribution to Figueira and Praveen),
  citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, *Parameterized synthesis for
  fragments of first-order logic over data words*, FoSSaCS 2020, pp. 97–118,
  [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1),
  §3, Theorem 5 and its appendix proof (not read; unverified).
