# Exact one- and two-output counts

For two distinct $n$-bit inputs packed into $k$
blocks without truncation, let $C$ count the field points at which their polynomials agree.
With $Q=|F|=2^{m + w}$ and $D=2^w$, each target output occurs on $Q^2D$ seeds. For target
pair $(y,y')$, the exact seed count is $(Q-C)D^2$ plus $CQD$ if $y=y'$ (zero extra
otherwise). Moreover $C\lt k$, and $Q-C$ is nonnegative. The counts refer to uniform bit seeds.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(1), pp. 74–75; asks for a pair-probability upper bound. Here exact marginal and joint seed counts separate the C<k collision points and their extra diagonal mass.
