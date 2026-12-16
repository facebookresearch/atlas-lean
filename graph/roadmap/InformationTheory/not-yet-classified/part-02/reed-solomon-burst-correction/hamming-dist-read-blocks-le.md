# From burst errors to symbol errors

Suppose each symbol of a nonempty alphabet has a
distinct label of $m>0$ bits. Read back the $n$ consecutive labels of a transmitted word after
errors confined to $s$ windows of length $t$. At most $s(1+\lceil\max\{t-1,0\}/m\rceil)$
symbols differ from those transmitted, even when an unrecognized label is read as an arbitrary
symbol.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107, for the binary burst-correction problem. This finite formulation and its conventions are used here, rather than asserted in the exercise.
