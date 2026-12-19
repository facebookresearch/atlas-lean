# Exponential bound on the exponent of periodicity

In a length-minimal solution of a word equation of size $n$, no nonempty word repeats more than $2^{cn}$ times in a row, for a constant $0 < c < 2$; this is the Kościelski–Pacholski bound, and an exponential bound is optimal.

There is a constant $c$ with $0 < c < 2$ such that the following holds. Let $U = V$ be a word equation over a finite alphabet with $n = |U| + |V|$, and let $\sigma$ be a length-minimal (nonerasing) solution. If $w^\ell$ is a factor of $\sigma(U)$ for some nonempty word $w$, then

$$
\ell \le 2^{cn} .
$$

Equivalently, every word equation of size $n$ that has a nonerasing solution has [exponent of periodicity](exponent-of-periodicity.md) at most $2^{cn}$. The bound concerns length-minimal solutions only: a non-minimal solution can have arbitrarily large exponent of periodicity, as in $X = X$.

## Depends on

- [Length-minimal solution of a word equation](length-minimal-solution.md)
- [Exponent of periodicity](exponent-of-periodicity.md)

## Proof depends on

- [Reduction of periodicity to a nonnegative Diophantine system](periodicity-to-nonnegative-system.md)
- [Subdeterminant bound for minimal nonzero nonnegative solutions](subdeterminant-bound-for-minimal-nonzero-nonnegative-solutions.md)
- [Hadamard's determinant inequality](../../../../LinearAlgebra/positive-definite-matrices/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/hadamard-determinant-inequality.md)
- [Arithmetic–geometric mean inequality (equal weights)](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md)
- [Exponential bound for a power of the mean](exponential-bound-for-a-power-of-the-mean.md)

## Expansion

Jeż states the bound above for the evaluated side. Kościelski and Pacholski's Theorem 3.2 encodes $p-2$ for $p>2$ and an equation with at least two occurrences of constants, where their $p$ measures periodicity in the variable images. Case 2 of their construction allows $v_i=0$. Their proof of Theorem 4.5 estimates the coefficient minors and applies Theorem 4.1 to a minimal **nonzero nonnegative** solution, not a vector with every coordinate positive. The reduction page keeps the conventions of the two formulations distinct.

## Sources

- A. Kościelski and L. Pacholski, [Complexity of Makanin's Algorithm](https://doi.org/10.1145/234533.234543), *Journal of the ACM* 43(4) (1996), [Theorem 3.2 and Case 2 of its proof, pp. 677–680](https://ii.uni.wroc.pl/~aje/WordEq2015/papers/KoscielskiPacholski.pdf#page=8), and [Theorems 4.1 and 4.5, pp. 681–682](https://ii.uni.wroc.pl/~aje/WordEq2015/papers/KoscielskiPacholski.pdf#page=12).

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Lemma 1 (Section 2), which states the bound with $0 < c < 2$ for length-minimal solutions, citing Kościelski and Pacholski; Section 1 for optimality; Section 8 for the description of the original proof and for Theorem 5
- Volker Diekert, "Makanin's Algorithm for Solving Word Equations with Regular Constraints", Report Nr. 1998/02, Fakultät Informatik, Universität Stuttgart (1998), https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content; with minor modifications Chapter 12, "Makanin's Algorithm", of M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press (2002), 387–442, https://doi.org/10.1017/CBO9781107326019.013, Theorem 3.2 and its proof (Section 3)
