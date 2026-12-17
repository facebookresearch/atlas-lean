# Permanent printing of increasing unary blocks

From an empty input, for any number
of complete blocks there is a time after which every position in those blocks contains its
specified bit. The equality concerns the tape symbol itself, including during later sweeps.

## Sources

- Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 6, Exercise 3(b), p. 17, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for permanent correctness of every prefix of the stream. This proof establishes stabilization on literal tape cells at all sufficiently late times for the machine defined here.
