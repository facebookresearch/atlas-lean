# The loop criterion for consistency

Let $\sigma$ be a combinatorial substitution and $P$ a pattern. Write
$\mathcal C_\sigma$ for the two-cell starting patterns of its rules. A path in
$P$ follows translates of these pairs; its image vector $\omega_\sigma$ is
the sum of the successive rule displacements, with the sign reversed for a
backwards step. A loop is a path whose last cell is its first; it is simple
if it does not self-intersect apart from closing up.

The following conditions are equivalent:

1. Any two $\mathcal C_\sigma$-paths in $P$ with the same initial and final
   cells have the same image vector.
2. Every $\mathcal C_\sigma$-loop in $P$ has image vector zero.
3. Every simple $\mathcal C_\sigma$-loop in $P$ has image vector zero.

On a $\mathcal C_\sigma$-covered pattern (one in which every two cells are
joined by such a path), the first condition is consistency on $P$.

## Proof

Following one path and then the reverse of another compares their image
vectors around a loop. If a loop $(c_1,\ldots,c_n)$ with nonzero image vector
repeats a cell before the closing step, say $c_i=c_j$ with $i<j<n$, it can
be split at that repeat into two shorter loops. Their image vectors add to the
original one, so one of them still has nonzero image vector. Repeating the
split gives a simple loop with nonzero image vector.

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, [“Consistency of multidimensional combinatorial substitutions”](https://doi.org/10.1016/j.tcs.2012.03.050), *Theoretical Computer Science* 454 (2012), 178–188. [arXiv:1112.1841v2](https://arxiv.org/abs/1112.1841v2), §§2.3–2.4, Proposition 2.2 and its proof, pp. 3–4.
