# Halting is undecidable for two-counter machines whose counters are unbounded when they do not halt

A *two-counter machine* is a deterministic program over two counters holding natural numbers,
which it increments, decrements and tests for zero, as [two-register Minsky programs and
finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
defines; here both counters start at $0$ and there is no input.

**Theorem.** There is no algorithm that, given a deterministic two-counter machine $Z$ with
both counters initially $0$ such that, if $Z$ does not halt, each of its two counters takes
arbitrarily large values along its computation, decides whether $Z$ halts.

The promise is what distinguishes this from the plain halting problem for two-counter
machines: the machines the statement quantifies over are only those whose non-halting
computations drive both counters beyond every bound, and the halting question is undecidable
already for them. Proposition 14 and Corollary 15 of the source use the statement in that
form.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; read as arXiv:1903.03018v1, <https://arxiv.org/abs/1903.03018v1>, whose numbering is used here: the proof of Proposition 14, which states the undecidability of halting for a machine "with no input but with two (unrestricted) counters $C_1$ and $C_2$ that are initially set to zero", citing Minsky, and adds "In fact, we may assume that if $Z$ does not halt, it goes into an infinite loop with increasing counter values."
- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory
  of Turing machines", *Annals of Mathematics* 74 (1961) 3, pp. 437–455, the source's
  reference for the undecidability of halting.
