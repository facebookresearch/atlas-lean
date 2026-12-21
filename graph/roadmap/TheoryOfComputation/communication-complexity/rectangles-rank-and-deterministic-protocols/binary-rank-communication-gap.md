# Binary rank can grow linearly with communication

On two $n$-bit strings take the
inner product modulo two. Its zero-one matrix over the two-element field has rank exactly
$n$. For $n\ge8$, every public-coin two-party protocol for this function with error at most
one third on each input has worst-case bit cost at least $n/4$. The shared seed is uniform
on a finite nonempty set. Thus a logarithmic bound in the binary rank cannot hold even with
bounded error, let alone for exact deterministic computation.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
