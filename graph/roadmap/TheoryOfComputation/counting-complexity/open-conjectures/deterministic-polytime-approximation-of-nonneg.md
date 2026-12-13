# Deterministic approximation of the permanent of nonnegative matrices

The permanent of a nonnegative matrix has a randomized fully polynomial-time approximation scheme, but the best deterministic polynomial-time algorithms approximate it only within exponential factors. The open question asks whether a deterministic polynomial-time algorithm achieves a subexponential, polynomial, or $1+\varepsilon$ approximation factor.

For an $n \times n$ matrix $A$ with nonnegative rational entries let

$$
\operatorname{per}(A) = \sum_{\sigma \in S_n} \prod_{i=1}^{n} A_{i,\sigma(i)} .
$$

A deterministic algorithm approximates the permanent within a factor $\rho(n) \ge 1$ if, on every such $A$, it outputs a number $Z$ with $Z \le \operatorname{per}(A) \le \rho(n)\,Z$, in time polynomial in $n$ and the bit length of $A$.

**Question.** Is there a deterministic polynomial-time algorithm achieving any of the following, listed from strongest to weakest: (a) for every rational $\varepsilon > 0$, the factor $1 + \varepsilon$, in time polynomial in $n$, $1/\varepsilon$ and the bit length of $A$ (a deterministic FPTAS); (b) a factor $n^{O(1)}$; (c) a factor $2^{o(n)}$?

Boundary case: $\operatorname{per}(A) = 0$ exactly when the bipartite graph of positive entries has no perfect matching, which a deterministic algorithm decides in polynomial time, so the multiplicative requirement is consistent with outputting $Z = 0$ there.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A deterministic algorithm meeting (c) answers the weakest form positively, and one meeting (a) answers all three. Evidence against would be a proof that a deterministic algorithm achieving (a), (b) or (c) implies a derandomization consequence believed to be out of reach, or an unconditional lower bound for a natural class of deterministic methods.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Jerrum, Sinclair and Vigoda gave a randomized fully polynomial-time approximation scheme. Deterministically, Linial, Samorodnitsky and Wigderson achieved the factor $e^{n}$ via matrix scaling, and Anari and Rezaei proved that the Bethe permanent approximates within $\sqrt{2}^{\,n}$ and that this analysis is tight. Two 2026 preprints claim deterministic factors $c^{n}$ with constants $c < \sqrt{2}$; they are unrefereed in the versions cited, and no subexponential factor is known.

## Sources

- M. Jerrum, A. Sinclair and E. Vigoda, "A polynomial-time approximation algorithm for the permanent of a matrix with nonnegative entries", *Journal of the ACM* 51 (2004).
- N. Linial, A. Samorodnitsky and A. Wigderson, "A deterministic strongly polynomial algorithm for matrix scaling and approximate permanents", *Combinatorica* 20 (2000), [author's copy](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/LSW98/final.pdf).
- N. Anari and A. Rezaei, "A tight analysis of Bethe approximation for permanent", [arXiv:1811.02933](https://arxiv.org/abs/1811.02933).
- N. Anari, "Beyond the Bethe approximation of the permanent", preprint, arXiv:2608.28031. The source is an unrefereed preprint.
- I. Narang and W. Perkins, "Structural corrections to the Bethe approximation of the permanent", preprint, arXiv:2608.31061v1. The source is an unrefereed preprint.
