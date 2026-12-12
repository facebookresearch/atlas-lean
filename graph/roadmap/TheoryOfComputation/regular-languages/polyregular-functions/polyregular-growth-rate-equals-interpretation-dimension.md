# Growth rate of a polyregular function equals its MSO interpretation dimension

For a string-to-string MSO interpretation with a nonempty output, the growth rate of the function and the dimension of some interpretation defining it are given by the same exponent.

Polyregular functions are taken to be the [string-to-string MSO interpretations](string-to-string-mso-interpretation.md), whose dimension is the largest dimension of their components. The [growth rate](growth-rate-of-a-string-function.md) of a string function $f$ maps $n \in \{0, 1, \dots\}$ to the maximal length of $f(w)$ over inputs $w$ of length at most $n$.

**Theorem (Bojańczyk).** For every polyregular function $f$ with at least one nonempty output, given as a string-to-string MSO interpretation, one can compute $k \in \{0, 1, \dots\}$ such that $f$ is an MSO interpretation of dimension $k$ and the growth rate of $f$ is $\Theta(n^k)$.

## Remarks

The source's claims beyond the statement above. Abstract: "We prove that a polyregular function has output size $\mathcal{O}(n^k)$ if and only if it can be defined by an mso interpretation of dimension $k$". Section 1: "In Section 2, we show that the lower implication is an equivalence, i.e. the hierarchies for growth rate and dimension are the same, level by level. Furthermore, this hierarchy is computable, i.e. given a polyregular function one can compute its level $k$ in the growth rate (or equivalently, dimension) hierarchy. In particular, one can check if $k = 1$, i.e. if the function is regular." Section 2.1: "The dimension gives a simple upper bound on the growth rate: if an mso interpretation has dimension $k$ and the input structure has $n$ elements, then the output structure will clearly have $\mathcal{O}(n^k)$ elements." Section 2.1: "These extra features are used to make the definition more robust, e.g. so that functions with constant output size can be defined using dimension $k = 0$."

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

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Abstract and Section 1 (definition of the growth rate hierarchy and the dimension hierarchy; level $1$ is the regular functions), Section 2.1, Definitions 2.1–2.2 and Theorem 2.3 (the main result; polyregular functions viewed as the string-to-string MSO interpretations), Section 2.2 (quantifier elimination) and Section 2.3 (proof of Theorem 2.3).
