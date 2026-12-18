# The all-erased mask gives the sharp block erasure contraction factor

Encode a finite source into length-$n$ words over a finite alphabet. Each coordinate is erased
independently with probability $t\in[0,1]$; the receiver knows which coordinates remain. For
a source law $P$ and a strictly positive reference law $Q$, the mean divergence of the
revealed data conditional on the mask is at most $(1-t^n)D_f(P\Vert Q)$, for every convex
real generator on nonnegative arguments with $f(1)=0$. Here $D_f$ sums $Q f(P/Q)$ over the
alphabet. Since the mask has the same law in both experiments, the conditional mean is the
joint output divergence. Equality holds if each coordinate determines the source symbol,
in particular for repetition encoding. The source alphabet is nonempty.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §33.3, Corollary 33.9 and its erasure sharpness statement, pp. 636–637, for the KL case. The generator extension is proved for the stated finite experiment. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
