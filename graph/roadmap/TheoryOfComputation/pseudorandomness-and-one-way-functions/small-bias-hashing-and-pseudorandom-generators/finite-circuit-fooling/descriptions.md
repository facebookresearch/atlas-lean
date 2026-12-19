# Counting the bounded fan-in tests

For $m$ Boolean inputs and at most $m$ gates, the
number of descriptions is the sum over sizes $s$ of $(m+s)\prod_{i\lt s}16(m+i)^2$: a choice of
output wire, gate table and two predecessors per gate. In particular it is at most
$2^{8(m+1)^2}$. This coarse envelope suffices for logarithmic seed length.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1, Proposition 7.8, pp. 218–219; The proof needs at most $2^{\mathrm{poly}(m)}$ tests; here the description count is computed for the chosen basis and bounded by $2^{8(m+1)^2}$.
