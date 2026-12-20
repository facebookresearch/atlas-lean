# Effect of an entire binary block

Reading `w` from residue `r` shifts `r` by the width
of `w` and adds its unsigned big-endian value, with both operations taken modulo `m`.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives the one-bit update modulo five. The arbitrary-modulus formula for an entire block and arbitrary starting residue is proved here.
