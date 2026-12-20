# Longest shifted matches with a small edit budget

Compare the first $n$ letters of two independent sequences on a countable alphabet. Either the letters are i.i.d. from a common law $q$, with $p=\sum_a q_a^2\in(0,1)$, or the sequences are irreducible aperiodic finite-state Markov chains with common transition matrix $P$ and the same initial distribution, and $p\in(0,1)$ is the Perron root of $(P_{ij}^2)$. Let $M_n^{\mathrm{edit}}(k)$ be the longest match allowing shifts and at most $k$ deletions, insertions, single-letter corrections, or letter transpositions across the two compared windows. If the nonnegative integer budget $k=k(n)$ satisfies $k=o(\log n/\log\log n)$, then

$$\frac{M_n^{\mathrm{edit}}(k)}{\log_{1/p}n}\longrightarrow 2\quad\text{in probability}.$$

For a comparison allowing deletions only, the length is the number of matching letters left in the two windows after deletions, not the length of either window before deletion.

## Depends on

- [I.i.d. letters from index 1](iidletters.md)
- [Longest Match](longest-match-shifts/longest-match.md)
- [Irreducible stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Collision probabilities for two copies of a finite Markov chain](markov-word-collision-probability.md)

## Proof depends on

- [The Erdős–Rényi law with shifts](longest-match-shifts/ae-tendsto-longest-match-div-log.md)
- [Erdős–Rényi law with shifts for finite Markov chains](erdos-renyi-law-with-shifts-for-finite-markov-chains.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [First moment method](../../../Combinatorics/probabilistic-combinatorics/first-and-second-moment-methods/measure-real-one-le-le-integral.md)

## Proof

Let $M_n^{\mathrm{del}}(d)$ be the longest match allowing up to $d$ deletions in each word. An edited match of length $m$ leaves a match of length at least $m-2k$ with at most $2k$ deletions in each word: discard the matching positions affected by the edits, using at most two positions per operation. Thus

$$M_n\le M_n^{\mathrm{edit}}(k)\le M_n^{\mathrm{del}}(2k)+2k.$$

For a deletion-only match of length $m$ there are at most $n^2$ starting pairs and at most $\binom{m+d}{d}^2$ pairs of retained-position patterns. A prescribed pair of patterns has probability $p^m$ in the i.i.d. model. In the Markov model, after a matched letter, transitions without gaps in either word use $Q=(P_{ij}^2)$. Each intervening gap replaces that step by a product-entry matrix $(P^{r}_{ij}P^{s}_{ij})_{ij}$ for positive integers $r,s$. Every such matrix has nonnegative entries and row sums at most one. Since $Q$ and $P$ have the same positive paths, $Q$ is irreducible and has a strictly positive Perron vector $v$. Each gap matrix sends $v$ to at most $(\max v/\min v)v$, pointwise. There are at most $2d$ interrupted steps. Comparing the all-ones vector with $v$ gives a bound $C A^d p^m$ for constants $C,A$ fixed by the chain. The possible first letters only change the constant.

Consequently for $d=o(\log n/\log\log n)$ and $m=\lceil(2+\varepsilon)\log_{1/p}n\rceil$, the upper bound by the union over patterns tends to zero: the factor $A^d\binom{m+d}{d}^2$ is $\exp(o(\log n))$, whereas $n^2p^m\le n^{-\varepsilon}$. The exact-match laws give the lower bound in either model, and $2k/\log_{1/p}n\to0$.

## Sources

- R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Adv. Math. **55** (1985), 13–23, p. 14 (shared law), and Theorem 4 and Corollary 1, pp. 20–22 (both models, deletion patterns, and the reduction of other edits to deletions). <https://doi.org/10.1016/0001-8708(85)90003-9> ([author-hosted copy](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-058.pdf)).
