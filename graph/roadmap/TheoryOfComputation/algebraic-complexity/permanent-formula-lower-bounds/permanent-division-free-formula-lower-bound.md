# Division-free formula lower bound for the permanent, as a statement

This is the statement that the following holds. Let $n\ge32$ and let a division-free arithmetic formula with complex constants on the $n^2$ matrix entries evaluate symbolically to the permanent polynomial. Its number of variable leaves is at least $n^4/(128\log_2 n)$, with the comparison in the reals. This is a bound for formulas, not arbitrary arithmetic circuits. It has been claimed as Theorem 1.2 of Chapter 5 of OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* (p. 115; version of 6 August 2026), which also bounds the number of internal gates by $n^4/(256\log_2 n)$ and states the leaf bound for the total numbers of leaves and vertices. The source is a preprint; no published version is listed.

Kayal and Saptharishi's survey *A selection of lower bounds for arithmetic circuits* (in *Perspectives in Computational Complexity*, Birkhäuser, 2014) describes the lower bounds then known for general circuits and formulas as "very mild" (§3) and gives Kalorkoti's $\Omega(n^3)$ bound for formulas computing the permanent or the determinant (§3.2, Theorem 5; SIAM J. Comput. 14 (1985)).

## Depends on

- [Symbolic arithmetic formulas and variable-leaf size](symbolic-arithmetic-formulas.md)

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 5, "Circuit and Formula Lower Bounds for the Permanent" (version of 6 August 2026; a preprint): Theorem 1.2, p. 115.
- N. Kayal and R. Saptharishi, [*A selection of lower bounds for arithmetic circuits*](https://doi.org/10.1007/978-3-319-05446-9_5), in *Perspectives in Computational Complexity*, Progr. Comput. Sci. Appl. Logic 26, Birkhäuser, 2014, 77–115, §3 and §3.2, Theorem 5 (read in the authors' copy).
- [Claimed statement: `permanent_divisionFree_formula_logarithmic_lower_bound`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/C_PermanentFormulaLowerBound.lean#L82-L87)
