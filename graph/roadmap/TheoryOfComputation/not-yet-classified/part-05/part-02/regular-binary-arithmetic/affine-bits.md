# Fixed-width affine binary map

On a big-endian word of length $k$ and value $n$,
compute the $k$-bit encoding of $an+b$, discarding overflow. Leading zeros count toward
$k$, and the empty word maps to itself.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018, Lecture 4, Exercise 8(a–c), p. 20, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The three fixed-width operations are specified in the exercise. The general affine map with overflow discarded is defined here.
