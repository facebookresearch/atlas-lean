# Sparse BLR offsets need an affine soundness conclusion

Choose any set $A$ of second probes in the $n$-bit sign cube and let $d$ be its relative
size. There is a sign table at uniform distance exactly $d$ from the constant $-1$ such
that, for *every* offset $y$ in $A$, the three-probe linearity test with uniform first
probe $x$ rejects with probability at most $2d$. This test compares $f(x)f(y)$ with
$f(xy)$, with coordinatewise multiplication. Nevertheless the table has distance at
least $1/2-d$ from every unsigned parity, including the empty parity. The rejection bound
also holds when the offset is drawn using a uniform seed in any nonempty finite seed space
and an arbitrary map into $A$, independently of $x$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The discussion preceding Theorem 6.44, p. 159, gives a sparse-offset example explaining the need for affine rather than linear soundness. The per-offset finite rejection and distance estimates for arbitrary prescribed supports and seed laws are proved here.
