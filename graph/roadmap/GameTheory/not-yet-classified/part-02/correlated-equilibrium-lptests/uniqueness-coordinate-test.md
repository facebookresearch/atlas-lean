# Uniqueness from coordinate extrema

In a finite game with nonempty finite action sets
and rational utilities $u$, there is exactly one correlated distribution if and only if each
profile has the same minimum and maximum probability under the obedience constraints. Here
`coordinateValue` returns the maximum; the negative query maximizes the negated coordinate.
With $N$ joint profiles there are $2N$ signed queries. The equilibrium predicate minimizes
costs, so its cost table is $-u$.

## Sources

- Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §4.6, Theorem 4.6.1, p. 114. The coordinate test and its oracle query count are proved here.
