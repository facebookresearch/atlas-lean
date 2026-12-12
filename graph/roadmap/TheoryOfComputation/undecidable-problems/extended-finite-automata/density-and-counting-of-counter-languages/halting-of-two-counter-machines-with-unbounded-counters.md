# Halting is undecidable for two-counter machines that run away when they do not halt

A *two-counter machine* has no input and two counters over the natural numbers that it
increments, decrements and tests for zero, as on [two-counter machines are
universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md); both counters start at $0$.

**Theorem.** It is undecidable whether a given two-counter machine halts, and this stays so
for the machines that, whenever they do not halt, run into an infinite loop along which the
counter values increase without bound.

The strengthening is what a reduction needs when a simulating device must make unbounded
progress on a non-halting run, rather than merely fail to stop.

## Depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; read as arXiv:1903.03018v1, <https://arxiv.org/abs/1903.03018v1>, whose numbering is used here: the proof of Proposition 14, which states the undecidability of halting for a machine
  "with no input but with two (unrestricted) counters $C_1$ and $C_2$ that are initially set
  to zero", citing Minsky, and adds "In fact, we may assume that if $Z$ does not halt, it goes
  into an infinite loop with increasing counter values."
- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory
  of Turing machines", *Annals of Mathematics* 74 (1961) 3, pp. 437–455, the source's
  reference for the undecidability of halting.
