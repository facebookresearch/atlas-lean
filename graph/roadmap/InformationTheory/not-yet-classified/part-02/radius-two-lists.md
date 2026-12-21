# Exact radius-one and radius-two list sizes for a binary perfect code

Let $C$ be any set of binary words on a finite set of $n$ coordinates; linearity is not
required. Suppose every received word has a unique codeword at Hamming distance at most one.
The radius-$r$ list of a received word $x$ consists of the codewords differing from $x$ in at
most $r$ positions. Every radius-one list has size one. At radius two a codeword center has
only itself in the list; at any other center the list has size $(n+1)/2$, with exactly $n+1$
equal to twice its size. If the coordinate set is nonempty, a noncodeword center exists, so
the latter value is attained.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.1(1)–(3), p. 151. The exact counts extend the Hamming-code list bounds in the exercise to every binary perfect one-error-correcting code.
