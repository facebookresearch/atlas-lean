# Sharpness of the highly recursive color bound

For each integer $k\ge 3$ there is a highly recursive graph $G$ with $\chi(G)=k$ and $\chi_r(G)=2k-1$. This is the sharpness statement for the general upper bound, not the construction with degree bound $2k-2$.

## Proof sketch

Gasarch assigns a separate part of the vertex set to each candidate program. The building block is a $k$-by-$k$ grid in which two vertices are adjacent precisely when they differ in both coordinates. With at most $2k-2$ colors, either a row or a column has all its colors distinct, but not both. Along a chain of blocks the two possibilities alternate, although the chain itself is $k$-colorable.

The construction uses these chains to defeat each total candidate for a $(2k-2)$-coloring on its own part. It adds all neighbors of a vertex by the stage after its entry, so a program can recover its whole neighborhood. The uniform upper bound supplies the matching recursive coloring with $2k-1$ colors.

## Depends on

- [Highly recursive graphs](highly-recursive-graphs.md)
- [The recursive chromatic number](recursive-chromatic-number.md)

## Proof depends on

- [A uniform color bound for highly recursive graphs](uniform-recursive-color-bound.md)

## Sources

- W. Gasarch, [A survey of recursive combinatorics](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf), *Handbook of Recursive Mathematics*, vol. 2 (1998), §5.5, Definitions 5.22–5.23 and 5.26, Lemmas 5.25 and 5.27–5.29, and Theorem 5.30 and its proof, pp. 42–47 of the author's copy. Gasarch attributes the result to Schmerl [145] and the modified exposition to Beigel and Gasarch [13].
