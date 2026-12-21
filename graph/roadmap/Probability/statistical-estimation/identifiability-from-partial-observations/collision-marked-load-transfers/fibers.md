# Collision marks resolve every unequal-load pair and leave only equal-load flows

At most one ordered transfer occurs between distinct finite buckets; the initial loads are
known. Compare two rate tables with zero diagonal. Observe unordered moved-pair masses, the
same pair masses weighted by the change in collision count, and each bucket's mean net inflow.
Equal readings are equivalent to a skew difference supported within equal-load classes with
zero row sums. On unequal loads there is an explicit directional inverse. On three buckets, the
cyclic table with mass $1/3$ on each step $i\to i+1$ and its reverse are distinct, yet have the same
unordered pair masses and the same net inflows.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, collisions among stored keys, pp. 66–67. Vadhan analyzes static hash collisions. The weighted event readout and its directional ambiguity are proved here.
