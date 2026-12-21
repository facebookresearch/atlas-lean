# Probability of a prefix continuation

For a distribution on $n$-bit words, an index
$i\lt n$, a specified prefix $p$ of length $i$, and a bit $b$, sum the probabilities of the
words starting with $p$ and having bit $b$ in position $i$. Positions are numbered from zero.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, unpredictable-bit source in Proposition 6.6, p. 170: the book bounds conditional next-bit probabilities; this auxiliary sum computes the mass of a specified prefix and continuation.
