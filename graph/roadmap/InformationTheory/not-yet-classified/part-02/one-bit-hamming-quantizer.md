# A majority bit saves order square-root block distortion on a fair source

Draw a uniform word of $n>0$ bits. Store whether ones are at least as numerous as zeros,
and reconstruct every position by that one bit. With $S$ the number of ones minus the
number of zeros, the Hamming error count is $(n-|S|)/2$ for every word. Its mean is at most
$n/2-\sqrt n/(4\sqrt6)$. The bound concerns the unnormalized number of errors, not the
fraction of positions in error. Ties are encoded as one.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.15(b), p. 548, asks for a one-bit scheme with an unspecified square-root saving for large fair blocks. The majority reconstruction, exact pointwise loss and explicit finite-length constant here are proved here; no optimality among all one-bit quantizers is claimed. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
