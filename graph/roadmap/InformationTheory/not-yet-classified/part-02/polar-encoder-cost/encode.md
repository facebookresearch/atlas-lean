# Basic polar encoder with given retained set

Read the output positions in $S$ from the
butterfly in increasing order. The second component counts XOR gates plus retained bit readouts;
the choice of $S$ is not part of the encoder.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4.2, Algorithm 16.4.1, p. 321, for selecting the supplied indices after the transform. The readout counter is this implementation’s.
