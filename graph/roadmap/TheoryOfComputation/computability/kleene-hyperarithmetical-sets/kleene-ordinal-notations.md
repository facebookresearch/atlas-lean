# Kleene's system of ordinal notations

Use the enumeration $e\mapsto\varphi_e$ of unary partial computable functions given by
Mathlib's natural-number codes for partial recursive functions. An assignment gives a
natural number an ordinal and a set of strict predecessors. Rather than recurse over
the computable ordinals, take the least assignment judgment closed under these rules:

1. Assign $1$ the ordinal $0$ and the empty predecessor set.
2. If $b$ is assigned $\beta$ and predecessor set $P$, assign $2^b$ the ordinal
   $\beta+1$ and predecessor set $\{b\}\cup P$.
3. If $\varphi_e$ is total, each value $f(n)=\varphi_e(n)$ is assigned $\alpha_n$
   and predecessor set $P_n$, and $f(n)\in P_{n+1}$ for every $n$, assign
   $3\cdot5^e$ the ordinal $\sup_n\alpha_n$ and predecessor set $\bigcup_n P_n$.
   The hypothesis is increase in the notation order, not just in denotation.

The set $O$ consists of the numbers with an assignment. For a number $b$ assigned
$\beta$ and $P$, the denotation is $|b|_O=\beta$, and $a<_O b$ holds exactly for
$a\in P$. The rules do not use a bound at the Church–Kleene ordinal or characterize
which ordinals receive notations.

## Sources

- R. Weisshaar, *Some Results in Computability Theory*, University of Notre Dame doctoral dissertation (2019), [version 1](https://doi.org/10.7274/pr76f19199j), §1.2.2, pp. 4–5.
