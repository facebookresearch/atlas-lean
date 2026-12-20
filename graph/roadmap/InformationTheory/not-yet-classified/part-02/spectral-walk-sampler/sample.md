# Walk sampler from a packed bit seed

Given a graph on $m$-bit vertices and at every vertex a bijection from $b$-bit labels to its
neighbors, split a seed of length $m+tb$ into a start and $t$ successive labels. Return the
$t+1$ visited vertices, counting the start and retaining repeated visits; no rounding or
rejection sampling is used. The neighbor bijections are inputs to the evaluator.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, discussion of Theorem 4.23, pp. 100–101: the text counts random bits asymptotically; the packed dyadic evaluator is defined here.
