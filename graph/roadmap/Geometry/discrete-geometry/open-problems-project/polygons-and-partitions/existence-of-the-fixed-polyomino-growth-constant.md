# Existence of the fixed polyomino growth constant

For each positive integer $n$, let $t(n)$ count the polyominoes of order $n$ up to translation alone. There is a positive real number $\lambda$, called **Klarner’s constant**, such that

$$
\lim_{n\to\infty} t(n)^{1/n}=\lambda.
$$

## Depends on

- [Polyomino counts by symmetry](polyomino-counts-by-symmetry.md), specifically the fixed count $t(n)$.

## Proof depends on

- The initial count $t(1)=1$ and the product inequality $t(m)t(n)\le t(m+n)$ for positive integers $m,n$ (Barequet and Shalah, §1, Figure 1 and the paragraph on Klarner’s constant).
- The injective encoding of fixed polyominoes of order $n$ by length-$n$ words over eight symbols (Barequet and Shalah, §2, Figure 2 and the paragraph after (1)).
- [Fekete’s lemma for subadditive sequences](../../../../Analysis/sequences-and-series/convergence/real-sequences-and-subsequences/fekete-s-subadditive-lemma/the-normalised-limit-of-a-subadditive-sequence.md)
- Continuity of the real exponential function.

## Sources

- Gill Barequet and Mira Shalah, [*Improved Upper Bounds on the Growth Constants of Polyominoes and Polycubes*](https://arxiv.org/abs/1906.11447v2), Algorithmica 84 (2022), 3559–3586; arXiv:1906.11447v2, §1, p. 1 (the root limit, credited there to Klarner), and §2, pp. 2–3 (Eden’s encoding).
- [The Open Problems Project, Problem 37, *Counting Polyominoes*](https://topp.openproblem.net/p37), revision of 14 December 2026, Partial and Related Results, first paragraph (existence of the limit).
- Mathlib, [continuity of the real exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Exp.lean#L153 "Real.continuous_exp").
