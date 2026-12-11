# Mortality of a deterministic Turing machine

Let $M$ be a deterministic Turing machine with a finite set of states and a finite tape alphabet. A transition reads a symbol, writes a symbol, changes state and moves the head left or right. $M$ is *mortal* if there is a number $n\in\mathbb N$ such that, from every finite configuration, it halts in at most $n$ steps. The configuration specifies the state, the head position and the tape contents; the bound is the same for all of them. There is no designated initial state in this question. The machine halts when no transition applies.

## Depends on

- [Halting from a configuration](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-from.md)

## Proof depends on

None.

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §6.2, p. 7:24.
