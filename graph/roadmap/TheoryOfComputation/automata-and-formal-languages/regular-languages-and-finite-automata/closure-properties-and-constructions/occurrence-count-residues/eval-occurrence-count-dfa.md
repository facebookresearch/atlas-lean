# State after reading a word

On input $w$, the first component is the single-keyword
matcher state. The second is the length of the list of matching offsets, reduced modulo $m$.
A match at one offset does not exclude matches at nearby offsets.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(e), printed p. 21 (PDF p. 56), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise concerns binary $0110$ parity; the invariant for arbitrary patterns is proved here.
