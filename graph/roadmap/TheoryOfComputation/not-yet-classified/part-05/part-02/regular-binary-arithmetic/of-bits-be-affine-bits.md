# Value of the fixed-width affine image

Decoding the output gives the affine value
modulo $2^k$, where $k$ is the input length, including modulus one for the empty word.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018, Lecture 4, Exercise 8(a–c), p. 20, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise specifies truncation in those three special cases. The modular value formula for the general affine map, including width zero, is proved here.
