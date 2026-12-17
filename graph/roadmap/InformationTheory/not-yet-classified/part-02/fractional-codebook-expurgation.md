# Expurgation controls every retained message by a fractional moment of pairwise affinity

Let $p$ be any input distribution for a finite channel $W$, with nonempty finite alphabets.
For $\rho\ge1$, put $K=\sum_{a,b}p_a p_b (\sum_y\sqrt{W_{ay}W_{by}})^{1/\rho}$.
For blocklength $n$ and $M>0$ one can select at least $M$ entries of a list of $2M$ words
such that, for every selected message, the sum of its product affinities to all other
selected messages is at most $[2(2M-1)K^n]^\rho$. This controls the pairwise union bound
for maximum-likelihood decoding; the count refers to message labels, not distinct words.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part IV, Exercise IV.31(c,d), p. 469, asks for an expurgated coding bound via a median estimate in base-two exponent form. The finite list-selection statement, including its retained size and explicit factors, is proved here in affinity units. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
