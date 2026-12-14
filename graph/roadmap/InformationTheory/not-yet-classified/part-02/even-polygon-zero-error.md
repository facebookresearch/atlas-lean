# Zero-error codes on an even polygon

A channel has $2m$ cyclically ordered symbols,
$m\ge1$. Each input may produce itself or its successor, and no other output. For $n$ uses
without feedback, a code for $M$ messages can decode every possible output correctly exactly
when $M\le m^n$. Thus grouping consecutive vertices into pairs does not lose any zero-error
rate: a block carries up to $m^n$ distinguishable messages, or $\log_2 m$ bits per use for
positive block lengths. The statement depends on the possible outputs, not their probabilities.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §23.3.1, Remark 23.2(3), pp. 451–452, for the even-polygon capacity. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
