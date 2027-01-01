# Growth rate of a polyregular function equals its MSO interpretation dimension

For polyregular functions the output size and the logical dimension are the same number: a function with output size $O(n^k)$ can always be written as an MSO interpretation of dimension $k$.

The *growth rate* of a string function $f$ maps $n \in \{0, 1, \dots\}$ to the maximal length of $f(w)$ over inputs $w$ of length at most $n$. A [string-to-string MSO interpretation](string-to-string-mso-interpretation.md) of dimension $k$ (the largest dimension of its components) clearly has growth rate $O(n^k)$.

**Theorem (Bojańczyk).** For every polyregular function $f$ with a non-empty output on some input, given as a string-to-string MSO interpretation, one can compute $k \in \{0, 1, \dots\}$ such that $f$ is an MSO interpretation of dimension $k$ and the growth rate of $f$ is $\Theta(n^k)$. The function whose output is empty on every input is excluded: it is an MSO interpretation of dimension $0$, but its growth rate is $0$, which is $\Theta(n^k)$ for no $k$.

Consequently, for each $k$, a polyregular function has growth rate $O(n^k)$ if and only if it is an MSO interpretation of dimension $k$, and the least such $k$ is computable. Dimension $1$ is the case of the regular string functions, so it is decidable whether a polyregular function is regular, and a polyregular function is regular exactly when its output is linear in its input; dimension $0$ is the case of bounded output.

The proof eliminates redundant variables from universe formulas. A quantifier-elimination step, based on Simon's factorization forest theorem, splits every polyregular function into a linear preprocessing followed by a quantifier-free interpretation; in the quantifier-free form the remaining variables are independent enough that the growth rate of some universe formula is exactly $\Theta(n^k)$.

## Depends on

- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Proof depends on

- [Polyregular functions are exactly the string-to-string MSO interpretations](polyregular-functions-are-string-to-string-mso-interpretations.md)
- [String-to-string MSO interpretation](string-to-string-mso-interpretation.md)

## Expansion

The proof needs pages for the quantifier elimination theorem for polyregular functions (Theorem 2.5 of the source, via factorization forests) and for the growth computation of quantifier-free universe formulas; Simon's factorization forest theorem is a further prerequisite with no ATLAS page.

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 1 (definition of the growth rate hierarchy and the dimension hierarchy; level $1$ is the regular functions), Section 2.1, Definitions 2.1–2.2 and Theorem 2.3 (the main result), Section 2.2 (quantifier elimination) and Section 2.3 (proof of Theorem 2.3).
