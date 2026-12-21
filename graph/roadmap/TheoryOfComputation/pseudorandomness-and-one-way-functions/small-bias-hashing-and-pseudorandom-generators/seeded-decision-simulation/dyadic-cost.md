# Cost for a dyadic seed space

Enumerate the $d$-bit strings exactly once. If the
generator costs at most $u$ per seed and the test at most $v$ on its generated outputs,
the total charge of the simulator is at most $2^d(u+v)$. This counts the supplied call
costs only; the cost of constructing the seed list is not included.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1.2, Theorem 7.5, pp. 216–217, gives a deterministic time-class inclusion for a uniform generator; this finite call-cost inequality is proved here.
