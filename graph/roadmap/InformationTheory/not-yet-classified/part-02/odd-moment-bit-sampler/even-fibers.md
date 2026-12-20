# Exact joint uniformity at even strength

Fix binary linear coordinates $\phi$ of dimension $m$ on a field $E$. Label $n$ positions
injectively by nonzero elements of $E$ (so $n\le 2^m-1$). Use one common uniform binary seed on
$s$ blocks of $m$ bits; at each position output its dot product with the odd-power features.
For every ordered selection of $h\le2s$ distinct positions and every target bit vector, the
number of seeds yielding that target is exactly $2^{sm-h}$. The seed length satisfies $h\le sm$,
so the exponent is nonnegative and every pattern has probability $2^{-h}$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercises 5.11(5), p. 105, and 5.15, p. 107; the latter asks for a shorter k-wise-independent bit sampler using the BCH redundancy bound; here any h≤2s distinct nonzero labels and any h-bit pattern have exactly 2^(sm−h) seeds, hence probability 2^(−h).
