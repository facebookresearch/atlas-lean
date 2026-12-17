# Bit capacity of seeds, signed counters and block numerators

Assume the prefix traffic is at most $W$ and each fixed seed has $b$ bits. The persistent
bank fits in $rt(b+\lceil\log_2(2W+1)\rceil)$ bits. Each block numerator is at most
$tW^2$, and there are exactly $rt$ seed evaluations per update. This charges the supplied
seed representation; a short-seed hash family and machine-level runtime are not proved.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3)–(4), p. 76; the source describes asymptotic space for hash seeds and counters on insertions. The finite signed capacities here are conditional on the supplied seed width.
