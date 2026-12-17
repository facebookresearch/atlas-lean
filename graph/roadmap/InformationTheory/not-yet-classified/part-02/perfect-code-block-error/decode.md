# Unique radius-one decoder

For a finite binary code of length $n$ whose closed
radius-one balls partition the word space, search the code for the unique member within one
bit change of the received word. This decoder has neither a tie case nor a failure output.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS gives the perfect-packing characterization. The unique-cover decoder used here is defined
from that partition, without claiming its computation time.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
