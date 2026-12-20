# Binary nonpalindrome grammar

Over the alphabet $\{0,1\}$, the start symbol is $S$
and the productions are $S\to 0S0\mid 1S1\mid 0Z1\mid 1Z0$ and
$Z\to\varepsilon\mid 0Z\mid 1Z$. The terminal bits $0,1$ are represented by `false`,
`true`; as nonterminals, `true` represents $S$ and `false` represents $Z$.

## Sources

- J. Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring 2018 notes, last updated December 28, 2018, Lecture 5, §5.4, second example, p. 7.
