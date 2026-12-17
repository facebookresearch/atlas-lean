# A suffix selecting one residue

Suppose `m` is odd and `m ≤ 2 ^ t`. Encode the additive
inverse of `r * 2 ^ t` modulo `m` in exactly `t` bits. Starting from `s`, the tracker accepts
this suffix exactly when `s = r`.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2, p. 14, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source uses pairwise distinguishing suffixes modulo five. A common-width suffix selecting one specified residue against all others for odd $m$ is proved here.
