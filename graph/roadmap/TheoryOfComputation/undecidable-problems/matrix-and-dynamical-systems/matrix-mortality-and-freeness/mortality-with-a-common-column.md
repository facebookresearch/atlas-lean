# Mortality with rank-one generators sharing a column factor

Let $d\ge 1$ and let $S$ be a finite set of $d\times d$ integer matrices invertible over
$\mathbb Q$. Fix a nonzero integer column $c$ of length $d$ and a finite family of nonzero
integer rows $r_j$ of length $d$, indexed by $j\in J$. Put $B_j=c r_j$ and
$E=S\cup\{B_j:j\in J\}$. Both $S$ and $J$ may be empty.

For any $j,k\in J$ and any product $U$ of elements of $S$, including the empty product $I_d$,

$$
B_j U B_k=(r_j U c)B_k.
$$

A nonempty word in these generators has product zero if and only if it contains a contiguous
block consisting of $B_j$, a word over $S$ with product $U$, and $B_k$, with $r_j U c=0$.
The middle word may be empty. Generators are labelled by their roles in the word,
even if some matrices coincide, and repetitions are allowed.

In particular, $E$ is [mortal](the-matrix-mortality-problem.md) if and only if
$S\cup\{B_j\}$ is mortal for some $j\in J$.

## Depends on

- [The matrix mortality problem](the-matrix-mortality-problem.md)

## Proof depends on

None.

## Expansion

The component results are the scalar product formula for a string of rank-one factors and
nonvanishing of the outer column and row under invertible changes of coordinates.

## Sources

- ATLAS, [The matrix mortality problem](the-matrix-mortality-problem.md), for the definition of mortality. The common-column criterion is derived here.
