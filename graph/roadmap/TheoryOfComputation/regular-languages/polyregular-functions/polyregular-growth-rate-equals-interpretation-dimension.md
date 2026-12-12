# Growth rate of a polyregular function equals its MSO interpretation dimension

For polyregular functions the output size and the logical dimension are the same number: a function with output size $O(n^k)$ can always be written as an MSO interpretation of dimension $k$.

The [growth rate](growth-rate-of-a-string-function.md) of a string function $f$ maps $n \in \{0, 1, \dots\}$ to the maximal length of $f(w)$ over inputs $w$ of length at most $n$. A [string-to-string MSO interpretation](string-to-string-mso-interpretation.md) of dimension $k$ (the largest dimension of its components) clearly has growth rate $O(n^k)$.

**Theorem (Bojańczyk).** For every polyregular function $f$, given as a string-to-string MSO interpretation, one can compute $k \in \{0, 1, \dots\}$ such that $f$ is an MSO interpretation of dimension $k$ and the growth rate of $f$ is $\Theta(n^k)$.

Consequently, for each $k$, a polyregular function has growth rate $O(n^k)$ if and only if it is an MSO interpretation of dimension $k$, and the least such $k$ is computable. Dimension $1$ is the case of the regular string functions, so it is decidable whether a polyregular function is regular, and a polyregular function is regular exactly when its output is linear in its input; dimension $0$ is the case of bounded output.

The proof eliminates redundant variables from universe formulas. By the [quantifier elimination theorem](quantifier-elimination-for-polyregular-functions.md), which rests on Simon's factorization forest theorem, the function is a linear preprocessing followed by a quantifier-free interpretation on trees of bounded height; for such an interpretation the [dimension equals the growth rate exponent](growth-rate-equals-dimension-for-quantifier-free-interpretations.md). Since the yield of a tree is length-preserving and surjective on the trees of the grammar, the growth rates of $f$ and of the quantifier-free interpretation agree, and $f$ is the composition of a linear MSO interpretation with a first-order interpretation of dimension $k$.

## Depends on

- [Growth rate of a string-to-string function](growth-rate-of-a-string-function.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Growth rate of a string-to-string function](growth-rate-of-a-string-function.md)
- [Growth rate equals dimension for quantifier-free interpretations on trees](growth-rate-equals-dimension-for-quantifier-free-interpretations.md)
- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-mso-interpretations.md)
- [Quantifier elimination for polyregular functions](quantifier-elimination-for-polyregular-functions.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 1 (definition of the growth rate hierarchy and the dimension hierarchy; level $1$ is the regular functions), Section 2.1, Definitions 2.1–2.2 and Theorem 2.3 (the main result), Section 2.2 (quantifier elimination) and Section 2.3 (proof of Theorem 2.3).
