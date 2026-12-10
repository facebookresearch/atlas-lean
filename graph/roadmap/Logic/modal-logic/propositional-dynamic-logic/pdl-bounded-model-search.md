# Bounded model search for PDL

Use natural-number names for atomic propositions and atomic programs, with the two sorts
kept distinct. The input is a PDL formula $\varphi$. Compute
$B=2^{|\operatorname{FL}(\varphi)|}$ and collect the finite sets of proposition and program
names occurring anywhere in $\varphi$, including inside tests and iterations.

To compute $\operatorname{satSearch}(\varphi)$, run the following finite search:

1. For each $n$ from $1$ through $B$, use the worlds $0,\ldots,n-1$. Enumerate every
   assignment of an $n$-bit truth vector to each collected proposition and an $n$-by-$n$
   Boolean matrix to each collected atomic program. All other symbols are interpreted as
   empty.
2. Evaluate $\varphi$ as an $n$-bit vector by mutual recursion on the formula and program
   syntax. An atom evaluates to its assigned truth vector and an atomic program to its
   assigned matrix. Use an all-false vector for falsity, pointwise implication for implication, and
   for a box take at each world the conjunction of the body bits for all successors in the
   program matrix. For program choice use entrywise disjunction, for sequence use Boolean
   matrix composition in execution order, and for a test use the diagonal matrix of the
   guard vector. For iteration use the Boolean union of the identity and powers $1$ through
   $n-1$ of the body matrix.
3. Return `true` as soon as some resulting vector has a true bit; return `false` if the
   enumeration is exhausted. Define $\operatorname{validSearch}(\varphi)$ to be the Boolean
   negation of $\operatorname{satSearch}(\neg\varphi)$.

## Depends on

- [PDL formulas](propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](propositional-dynamic-logic-pdl/program.md)
- [Fischer–Ladner closure for PDL](fischer-ladner-closure.md)

## Sources

- D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, §5.2, pp. 167–168 (relational clauses); §6.2, Theorem 6.5 and its decidability corollary, pp. 198–199; §8.1, p. 211 (bounded enumeration, before the separate exponential-time algorithm).
- A. Platzer, [*Theory of Dynamic Logic*](https://www.cs.cmu.edu/~fp/courses/15816-s10/lectures/25-DLtheo.pdf), 15-816 Lecture 25, April 27, 2010, Theorem 4, p. L25.4.
