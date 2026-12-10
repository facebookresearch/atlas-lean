# Per-size circuit bound from a trilinear rank bound

For every field $F$ and natural numbers
$q$, $r$ with $q \ge 2$ and $q^2 < r$, if the $q \times q$ matrix multiplication tensor over $F$
has trilinear rank at most $r$, then for every $n \ge 1$ some arithmetic circuit over $F$
computes the product of two $n \times n$ matrices with at most
$r (1 + 6 r q^2)\, n^{\log_q r}$ gates.

## Sources

- the recursion in the proof of [B2013, Theorem 5.2]; the constant $r (1 + 6 r q^2)$ is that of the dense encoder and decoder here.
