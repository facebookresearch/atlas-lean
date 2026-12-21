# Exact query accounting with supplied bounds

If the list builder costs at most $u$
queries and every predictor invocation at most $v$, preprocessing uses at most $u+Lmnv$
received-word calls on any tapes. The bank is indexed even if some candidates are duplicates.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 7.12(2)–(3), p. 276, asks for efficient decoding. This bound charges actual oracle calls under supplied budgets, not the time to construct the original list.
