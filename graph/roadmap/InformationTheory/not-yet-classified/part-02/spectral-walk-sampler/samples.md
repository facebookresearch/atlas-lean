# Rounded sample count from a two-sided exponential tail

For a positive tail coefficient $C$, accuracy $\varepsilon>0$ and failure budget
$0\lt \delta\le1$, choose the ceiling of $4\ln(2/\delta)/(C\varepsilon^2)$,
with a minimum of one sample. This counts visited vertices, including the starting vertex,
not edges. The logarithm is natural.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Theorem 4.23, p. 101: the source gives an asymptotic sample count; this rounded prescription in terms of a Chernoff coefficient is defined here.
