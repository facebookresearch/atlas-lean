# Lattice boxes bound the minimum distance count from above

For each fixed integer $d\ge3$ there is a constant $C_d>0$ such that for every integer $n\ge1$ there exists a set of $n$ distinct points in Euclidean $\mathbb R^d$ that determines at most $C_d n^{2/d}$ distinct distances, including zero. In dimension three this gives the upper exponent $2/3$.

## Expansion

Statement prerequisites:

- [Minimum number of distinct distances](../../../../part-01/distinct-and-unit-distances/minimal-distinct-distances.md).

Proof prerequisites:

Solymosi and Vu (not read; unverified) take the integer lattice points $(x_1,\ldots,x_d)$ with $1\le x_i\le n^{1/d}$, when $n^{1/d}$ is an integer; every distance between two of them is the square root of a positive integer less than $dn^{2/d}$, which shows that the minimum number of distinct distances is $O(n^{2/d})$. This is a construction for an upper bound on the minimum, not an upper bound on the distance count in every set.

## Sources

- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, §1, lattice construction on p. 113.
