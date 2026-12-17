# Largest compatible set

For any Boolean matrix and observed test bits, suppose a set
$S$ produces the observation: a row is positive exactly if it contains an item of $S$. The
decoder returns a set producing those same bits, and that returned set contains every set
that produces them. This conclusion does not require that the underlying set be sparse.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.3, Algorithm 22.3.2, p. 420, for the elimination rule; maximality on consistent inputs is established here.
