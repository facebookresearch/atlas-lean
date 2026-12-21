# MDS code

Let $F$ be a field and $C \le F^n$ a linear code of length $n$ and dimension
$k$. The code $C$ is MDS (maximum distance separable) if it corrects every pattern of $n - k$
erasures: for every set $S \subseteq [n]$ of $n - k$ erased coordinates, any two codewords of $C$
that agree on all coordinates outside $S$ are equal.

This includes the zero code ($k = 0$). For a nonzero code it is equivalent to meeting the
Singleton bound, $d(C) = n - k + 1$.

## Sources

- J. Brakensiek, S. Gopi, V. Makam, "Lower bounds for maximally recoverable tensor codes and higher order MDS codes", IEEE Trans. Inform. Theory 68(11) (2022), arXiv:2107.10822.
