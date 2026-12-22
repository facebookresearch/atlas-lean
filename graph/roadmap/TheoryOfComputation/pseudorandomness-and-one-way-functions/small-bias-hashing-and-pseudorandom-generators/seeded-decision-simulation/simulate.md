# Majority and its exact evaluation charge

Given a finite seed space, an ordered
list containing every seed exactly once, and per-call costs from the generator and decision
test, return one precisely when strictly more than half the seeds accept, together with the
cost of evaluating the list. A tie returns zero.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1.2, Theorem 7.5, pp. 216–217, uses majority with strict success margin; this ordered procedure also specifies tie behavior and its returned charge.
