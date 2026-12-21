# A fixed-size pool for affine list pruning

Let $V$ have $N$ elements over a finite field
of size $q$. Fix $r\ge1$ and $r\le M\le N$. If
$N^{s+1}\binom{q^s}{r}\binom Mr\lt \binom Nr$, there is one pool of exactly $M$ messages for
which every candidate list contained in an affine flat of dimension at most $s$ has fewer than
$r$ surviving messages. Taking the full flat as the candidate list gives the usual intersection
bound. The count allows repeated parametrizations of the same flat. No construction time or
list-decoding radius is asserted.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.4, discussion before Theorem 17.4.1, pp. 364–365, uses subspace-evasive message restrictions for explicit decoding; the fixed-size sampling criterion involving binomial coefficients is proved here.
