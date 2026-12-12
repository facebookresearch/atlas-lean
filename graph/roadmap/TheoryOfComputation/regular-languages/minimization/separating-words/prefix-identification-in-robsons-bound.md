# Prefix identification in Robson’s separating automata

Robson studies binary strings with a distinct end marker. A machine *finds* a prefix on a given input if it enters its designated state for the first time as it reads the last letter of that prefix. To *identify* a target prefix among finitely many competitors, the machine may use several designated states: on each candidate input, the first designated state it reaches determines exactly which prefix it has read; on the target, it reads at least the specified prefix before reaching that state.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)

## Proof depends on

- [One of two binary extensions has no short period](nonperiodic-binary-extension.md)
- [The least period bounds the spacing of occurrences](spacing-of-occurrences-of-a-word.md)
- [A logarithmic upper bound for words of unequal lengths](logarithmic-upper-bound-for-unequal-lengths.md)
- [Prime number theorem](../../../../NumberTheory/distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md)

## Expansion

Separate the early-mismatch estimate of Corollary 1 from the prefix-identification estimates of Theorem 2 and Corollary 2. The latter estimates distinguish the number of competitors from the number that still agree after an initial segment.

## Sources

- J. M. Robson, [“Separating strings with small automata”](https://gwern.net/doc/cs/algorithm/1989-robson.pdf), *Information Processing Letters* 30 (1989), pp. 209–214, §2, the definition of “finds” and Corollary 1; §3, the definition of “identifies,” Theorem 2 and Corollary 2.
