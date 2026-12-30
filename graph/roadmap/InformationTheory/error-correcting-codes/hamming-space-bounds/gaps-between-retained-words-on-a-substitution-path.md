# Gaps between retained words on a substitution path

Let $x,y$ be words of the same length $n\ge 0$ over an alphabet with
decidable equality. A substitution changes the symbol at exactly one
position to a different symbol in the alphabet. List the positions where
$x$ and $y$ differ as $i_1,\ldots,i_L$, in any order without repetition.
Put $u_0=x$. For $1\le k\le L$, form $u_k$ from $u_{k-1}$ by setting
position $i_k$ to $y_{i_k}$ and leaving all other positions unchanged.

Then $u_L=y$ and each step is a substitution. Retain any subset of the
indices $0,\ldots,L$ in increasing order. For any two retained indices
$p<q$, the words $u_p$ and $u_q$ differ in exactly $q-p$ positions, and
$q-p$ is the minimum number of substitutions taking $u_p$ to $u_q$.
In particular, neighbours in the retained sequence differ in just one
position if and only if their original indices are consecutive.

For $x=y$, including words of length zero, the sequence consists only
of $u_0$. If fewer than two indices are retained there is no pair to compare.

## Expansion

The endpoint identity, the distance between retained words and the
minimum substitution count.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Triangle inequality for Hamming distance](triangle-inequality-for-hamming-distance.md)

## Sources

- Derived here for words of fixed length. The distance inequality is
  Mathlib's [`hammingDist_triangle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Hamming.lean#L59-L65).
