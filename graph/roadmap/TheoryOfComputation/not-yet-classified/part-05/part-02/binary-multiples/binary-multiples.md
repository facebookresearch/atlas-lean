# Divisibility of a binary value

Read `false` as zero and `true` as one, most
significant bit first. A word belongs when its value is a multiple of `m`. Zero padding
on the left is allowed, and the empty word has value zero.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source recognizes big-endian multiples of five. The language for general $m$ is defined here with zero padding and empty word valued at zero.
