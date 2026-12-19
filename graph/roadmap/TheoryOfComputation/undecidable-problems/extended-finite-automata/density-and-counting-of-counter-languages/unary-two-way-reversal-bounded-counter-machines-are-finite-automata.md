# Unary two-way reversal-bounded counter machines are finite automata

A *two-way nondeterministic machine with reversal-bounded counters* has the two-way
head of [the deterministic two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md), with end-markers on both sides of the
input added and a transition relation, as in [reversal-bounded counter machines](reversal-bounded-counter-machines.md); it
accepts when it enters an accepting state. It has finitely many counters over the natural numbers that each transition increments, decrements or
leaves alone and whose zero tests it may read, each counter alternating between increasing and
decreasing at most a fixed number of times in every accepting computation.

**Theorem (Ibarra, Jiang, Tran and Wang).** For every such machine whose input alphabet has
one letter there is, effectively, a finite automaton with the same language; so every unary
language accepted by one of these machines is regular.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Deterministic two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra, T. Jiang, N. Tran and H. Wang, "New decidability results concerning two-way counter machines", *SIAM Journal on Computing* 24 (1995) 1, pp. 123–137, doi:[10.1137/S0097539792240625](https://doi.org/10.1137/S0097539792240625): the last result of its abstract, "nondeterministic two-way reversal-bounded multicounter machines are effectively equivalent to finite automata on unary languages, and hence their emptiness, containment, and equivalence problems are decidable also" (abstract read 2026-12-12; the article itself is behind a paywall, so no theorem number is given here). Ibarra and McQuillan cite this paper as their reference [11], with the volume misprinted as 23.
