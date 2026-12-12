# Unary two-way reversal-bounded counter machines are finite automata

A *two-way nondeterministic machine with reversal-bounded counters* is a two-way automaton as in [the deterministic two-way automaton](../../../regular-languages/automata-and-expressions/two-way-finite-automata/two-way-dfa.md), with end-markers on both sides of the input added; it accepts when it enters an accepting state, with
finitely many counters over the natural numbers that each transition increments, decrements or
leaves alone and whose zero tests it may read, each counter alternating between increasing and
decreasing at most a fixed number of times in every accepting computation, as in
[reversal-bounded counter machines](reversal-bounded-counter-machines.md) but with a two-way input head.

**Theorem (Ibarra, Jiang, Tran and Wang).** For every such machine whose input alphabet has
one letter there is, effectively, a finite automaton with the same language; so every unary
language accepted by one of these machines is regular.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Deterministic two-way automaton](../../../regular-languages/automata-and-expressions/two-way-finite-automata/two-way-dfa.md)

## Proof depends on

The construction is the source's; it is not broken down here.

## Sources

- O. H. Ibarra, T. Jiang, N. Tran and H. Wang, "New decidability results concerning two-way counter machines", *SIAM Journal on Computing* 24 (1995) 1, pp. 123–137, doi:[10.1137/S0097539792240625](https://doi.org/10.1137/S0097539792240625): the last result of its abstract, "nondeterministic two-way reversal-bounded multicounter machines are effectively equivalent to finite automata on unary languages, and hence their emptiness, containment, and equivalence problems are decidable also" (abstract read 2026-12-12; the article itself is behind a paywall, so no theorem number is given here). Ibarra and McQuillan cite this paper as their reference [11], with the volume misprinted as 23.
