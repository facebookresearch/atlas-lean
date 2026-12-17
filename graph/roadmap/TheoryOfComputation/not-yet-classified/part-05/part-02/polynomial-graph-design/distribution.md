# Exact intersection multiplicities about a fixed polynomial

Over a field of size $q$,
evaluate all $q^a$ coefficient vectors on the $ℓ$ distinct nodes. For any fixed message,
including zero, the number of messages with overlap exactly $j$ is the signed sum below.
The exponent $a-i$ is truncated at zero: prescribing at least $a$ agreements leaves just
the reference message. The binomial factor vanishes for $i\lt j$, where $i-j$ also truncates.
The self-intersection at $j=ℓ$ is included. Messages need not encode distinctly if $a>ℓ$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.4, Lemma 7.22 and Construction 7.23, p. 234, concern small pairwise intersections; the exact distribution here follows by binomial inversion for this family.
