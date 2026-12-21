# Joint law for a thresholded polynomial

Over any finite field $K$, take $n$ distinct evaluation points, $t$ coefficients supplied by a
bijection from uniform bit-string seeds, and a subset $E$ of field symbols. On every choice of
$s\le t$ distinct output labels, every pattern with $h$ ones has probability
$(|E|/|K|)^h(1-|E|/|K|)^{s-h}$. This asserts nothing about more than $t$ labels.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for exact t-wise dyadically biased bits. Here polynomial interpolation gives the full pattern law on at most t distinct labels for any marked subset of the field, with bias equal to its relative size.
