# One packed entry works on every query

Fix a target coefficient vector. Assume the
first-stage failure probability is at most $a$: outside this failure there is one candidate
with error at most $1/3$ on each basis query. With $2h$ independent repetitions drawn afresh
after the first list, the chance that no stored vector evaluates correctly everywhere is at
most $a+m(8/9)^h$. Only one good candidate per good list is needed: there is no factor $L$.
The conclusion is per target, not a simultaneous guarantee for all target codewords.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Definition 7.54, pp. 254–255, quantifies a good advice before the query, and Problem 7.12(3), p. 276, asks for deterministic Hadamard decoding. This finite preprocessing uses a supplied basis guarantee and proves an explicit simultaneous-query bound.
