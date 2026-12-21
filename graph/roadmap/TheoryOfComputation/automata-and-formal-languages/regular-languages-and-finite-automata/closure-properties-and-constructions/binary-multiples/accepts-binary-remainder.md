# Correctness of the residue test

Starting at zero, the remainder tracker accepts
precisely the big-endian words of value divisible by `m`, with leading zeros permitted
and the empty input denoting zero.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source recognizes multiples of five starting with remainder zero. The general modulus and the stated empty-word convention are treated here.
