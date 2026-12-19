# Description length of a block construction

Let $n=2^b$ with $b\ge1$ and partition $\{0,1\}^{3b}$ into blocks $V_1,\ldots,V_n$ of size $n^2$. Fix $i\in[n]$ and the subsets $A_j\subseteq V_j$ for $j\ne i$. With these pieces and the $3b$ coordinate sets fixed as inputs, a construction using $s\ge 1$ unions, intersections or complements can be described by a binary string of length $O(s(\log s+\log n))$. The description is relative to the fixed input sets; their contents are not charged to its length.

## Depends on

- [Discrete complexity of a set](discrete-complexity-of-a-set.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, proof of Lemma 9, p. 22:15.
