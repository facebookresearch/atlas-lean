# Binomial tail by counting complete rows

Out of $M^D$ rows, sum the counts having exactly $j$ hits, for $h\le j\le D$, when the target
has size $t\le M$. Here $M>0$; both natural differences in the expression are truncated at
zero in general. An empty summation interval contributes zero.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.1, pp. 286–287; The book defines the tail via iid Bernoulli trials; here it is defined by counting full M-ary words at each feasible hit count.
