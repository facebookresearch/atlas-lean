# Total advice over a full ordering

Use $ℓ$ distinct evaluation nodes over the
field of size $q$. Enumerate the $q^a$ messages without repetition. For each message count
$2^j$ table entries for each earlier block meeting it in $j$ points. Twice the total equals
$q^a$ times the full other-block sum in the preceding formula. The total does not depend on
the ordering, though the cost of an individual prefix can. Both subtractions truncate at zero.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.4, Construction 7.23, p. 234 and proof of Theorem 7.24, p. 235, use predecessor tables in the NW argument. The exact all-pairs total here is specific to the polynomial blocks (counted by message); no pseudorandomness or circuit-size claim is made.
