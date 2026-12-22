# A finite codebook bounds the squared-error gain for a standard Gaussian source

Encode a standard Gaussian vector by a measurable choice among
`M` reconstruction points. Let `G` be half the reduction in total squared error relative to
always reconstructing zero. Then `exp G` has mean at most `M`, expected distortion is at
least `n - 2 log M`, and the probability that `G ≥ u` is at most `M / exp u`. All logarithms
are natural. The encoder need not choose a nearest point.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.16(c), p. 548, asks for an asymptotic converse when the message count equals the dimension. The finite exponential moment and its expectation and tail consequences for arbitrary finite codebooks are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
