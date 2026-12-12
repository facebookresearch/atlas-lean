# Beating Ryser's Formula for the 0/1 Permanent

It is open whether the permanent of an $n \times n$ matrix with entries in $\{0, 1\}$ can be computed exactly in time $O((2-\varepsilon)^n)$ for a constant $\varepsilon > 0$; Ryser's inclusion-exclusion formula from 1963, with $O(n 2^n)$ arithmetic operations, is still the fastest method for general matrices.

For $A = (a_{ij}) \in \{0, 1\}^{n \times n}$ the permanent is the nonnegative integer

$$\mathrm{per}(A) = \sum_{\sigma \in S_n} \prod_{i=1}^{n} a_{i, \sigma(i)},$$

the number of perfect matchings of the bipartite graph with biadjacency matrix $A$. Ryser's formula reads

$$\mathrm{per}(A) = (-1)^n \sum_{X \subseteq \{1, \dots, n\}} (-1)^{|X|} \prod_{i=1}^{n} \sum_{j \in X} a_{ij}.$$

Computation is on a word-RAM with words of $\Theta(\log n)$ bits; integers of $O(n \log n)$ bits, enough to hold $\mathrm{per}(A) \le n!$, are manipulated in time polynomial in $n$.

**Question.** Is there a constant $\varepsilon > 0$ and an algorithm, deterministic or bounded-error randomized, that outputs $\mathrm{per}(A)$ exactly for every $A \in \{0, 1\}^{n \times n}$ in time $O((2-\varepsilon)^n)$?

The answer is sought for the value over the integers; modulo $2$ the permanent equals the determinant and is computable in polynomial time, and over other finite rings, or for sparse matrices, faster algorithms are known (see Status).

## Depends on

- [Permanent of an encoded 0-1 matrix](../complexity-of-the-permanent/perm-fun.md)

## Proof depends on

None.

## What would settle it

An exact algorithm with running time $O((2-\varepsilon)^n)$ on all $0/1$ matrices settles it positively. A negative answer implies that the #P-complete function $\mathrm{per}$ is not computable in polynomial time, that is, $\mathsf{FP} \ne \#\mathsf{P}$, so it is only expected conditionally, from a fine-grained hypothesis about counting.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Björklund and Williams state the question as a major open problem, even for binary matrices over the integers. They compute the permanent over any finite ring with $r \le n$ elements in deterministic time $2^{n - \Omega(n/r)}$, and the permanent of a $0/1$ matrix with exactly $d$ ones in each row and column in time $2^{n - \Omega(n/d^{3/4})}$. Valiant proved the $0/1$ permanent #P-complete ([page](../complexity-of-the-permanent/permanent-sharp-p-complete.md)); its parity is the determinant modulo $2$ ([page](../complexity-of-the-permanent/int-cast-permanent-eq-det.md)).

## Sources

- A. Björklund, R. Williams, "Computing permanents and counting Hamiltonian cycles by listing dissimilar vectors", *ICALP 2019*, LIPIcs 132, 25:1-25:14, [doi:10.4230/LIPIcs.ICALP.2019.25](https://doi.org/10.4230/LIPIcs.ICALP.2019.25). Introduction: the open question and Ryser's formula.
- H. J. Ryser, *Combinatorial Mathematics*, Carus Mathematical Monographs 14, Mathematical Association of America (1963).
- L. G. Valiant, "The complexity of computing the permanent", *Theoretical Computer Science* 8(2) (1979) 189-201, [doi:10.1016/0304-3975(79)90044-6](https://doi.org/10.1016/0304-3975(79)90044-6).
