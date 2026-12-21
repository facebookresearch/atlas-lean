# Exact simulation of any finite number of shared-head steps

From any configuration of $k$
tracks with finite pointed alphabets, the ordinary single-tape configuration after $n$ steps is
the encoding of the separate-track configuration after exactly $n$ steps, for every $n\ge 0$.
State and absolute head position agree, and each target cell encodes the entire column there.
Both machines use two-sided tapes and leave accepting and rejecting configurations fixed.

## Sources

- J. Erickson, *Models of Computation* (28 December 2018), Lecture 6, §6.6, “Multiple Tracks”, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture describes representing a fixed number of shared tracks by a product alphabet on a semi-infinite tape. Exact agreement after every finite number of steps, including for unrestricted initial contents on the two-sided tape, is proved here.
