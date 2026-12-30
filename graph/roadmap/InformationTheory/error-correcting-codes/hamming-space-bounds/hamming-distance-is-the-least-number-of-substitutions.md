# Hamming distance is the least number of substitutions

Let $x,y$ be words of the same length $n\ge 0$ over an alphabet with decidable equality. A *substitution* changes the symbol at exactly one position of a word to a different symbol of the alphabet. The least number $m\ge0$ for which there are words $x=w_0,w_1,\ldots,w_m=y$ of length $n$ such that each step from $w_{k-1}$ to $w_k$, $1\le k\le m$, is a substitution equals the [Hamming distance](triangle-inequality-for-hamming-distance.md) $d_H(x,y)$, the number of positions where $x$ and $y$ differ. For $x=y$ this number is $0$.

## Depends on

- [Hamming distance of two words](triangle-inequality-for-hamming-distance.md), for the definition of $d_H$

## Proof depends on

- [Distances along a substitution path](distances-along-a-substitution-path.md), for a path with $d_H(x,y)$ steps
- [Triangle inequality for Hamming distance](triangle-inequality-for-hamming-distance.md), for the lower bound

## Expansion

First compare the statement with the cited article. The proof has two short steps: a path of the stated length exists, and $m$ substitutions change the distance to $x$ by at most $m$.

## Sources

- The distance inequality is Mathlib's [`hammingDist_triangle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Hamming.lean#L59-L65).
- R. W. Hamming, "Error Detecting and Error Correcting Codes", Bell System Technical Journal 29 (1950), 147–160, DOI 10.1002/j.1538-7305.1950.tb00463.x: background for the distance, in the binary case (not read; unverified).

The statement and its proof are derived here, for words of fixed length.
