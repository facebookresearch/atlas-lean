# Count of successful simultaneous repairs

Split a systematic message over a finite
alphabet of $q$ symbols into $t$ erased symbols and arbitrary retained data. Suppose an encoder
provides check symbols indexed by $P$, with no linearity assumption. Give the decoder the
retained data and the check values on a fixed set $B\subseteq P$. For each fixed retained
message, at most $q^{|B|}$ of the $q^t$ erased tuples can be reconstructed exactly by this
decoder. The alphabet and the erased-coordinate index set have decidable equality.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §19.6, Exercise 19.6, p. 388 (single-symbol obstruction; multi-symbol counting bound proved here).
