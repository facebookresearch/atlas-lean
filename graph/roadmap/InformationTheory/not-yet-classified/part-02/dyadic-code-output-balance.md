# The dyadic source of a complete code tree has balanced output bits

For a finite full binary tree, its codewords are the left/right paths from the root to the
leaves. Give each leaf of depth $d$ mass $2^{-d}$. These masses sum to one. For a nontrivial
tree, the expected number of ones per source symbol divided by expected codeword length is
one half. It is this ratio, not the unweighted average of within-word bit fractions, that
counts emitted bits according to their frequency.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Theorem 10.9, (10.11), and its prefix-code proof, p. 208, uses independent fair bits to assign mass $2^{-d}$ to a prefix word of depth $d$. Normalization on a full finite tree and the ratio of expected ones to expected length are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here are this formalization’s own.
