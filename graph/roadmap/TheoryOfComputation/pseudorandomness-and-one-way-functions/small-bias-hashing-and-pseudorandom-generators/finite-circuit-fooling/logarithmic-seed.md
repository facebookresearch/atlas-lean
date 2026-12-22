# Explicit logarithmic seed budget

For every output length $m$ and error $\varepsilon>0$,
a table fooling all size-at-most-$m$ circuits in the specified two-input basis exists with
$d=4+2(\lceil\log_2(m+1)\rceil+\lceil\log_2\lceil1/\varepsilon\rceil\rceil)$ seed bits. The
base-two ceiling logarithm is zero at one. For small parameters this budget may exceed $m$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1, Proposition 7.8, pp. 218–219; The source states $O(\log m+\log(1/\varepsilon))$; here base-two ceiling logs yield a sufficient integer seed length, not necessarily below $m$.
