# Two one-way heads recognize valid accepting computations

Given a deterministic one-tape Turing machine $M$ with one read-write head
that never writes a blank, accepts by halting and halts only after an odd
number of moves of at least three, one can effectively construct a deterministic
one-way finite automaton $B$ with two heads such that

$$
L(B) = \mathrm{VALC}(M).
$$

Here $L(B)$ is the language accepted by $B$, and $\mathrm{VALC}(M)$ uses the
separated configuration words of [valid accepting computations](valid-accepting-computations.md).
The input alphabet of $B$ consists of the tape symbols and states of $M$ and the separator.

## Depends on

- [Valid accepting computations of a Turing machine](valid-accepting-computations.md)
- [Multi-head finite automata](multi-head-finite-automata.md)

## Proof depends on

None.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, p. 97, Example 9 and the preceding machine conventions.
