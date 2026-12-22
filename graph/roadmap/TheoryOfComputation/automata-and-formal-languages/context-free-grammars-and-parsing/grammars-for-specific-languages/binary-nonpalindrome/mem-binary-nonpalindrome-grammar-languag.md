# Correctness of the binary nonpalindrome grammar

Let $G$ have start symbol $S$ and
productions $S\to 0S0\mid 1S1\mid 0Z1\mid 1Z0$ and $Z\to\varepsilon\mid 0Z\mid 1Z$.
For every finite binary word $w$, $w\in L(G)$ if and only if $w^R\ne w$, where $w^R$ is $w$
read backwards.

## Sources

- J. Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf), Spring 2018 notes, last updated December 28, 2018, Lecture 5, §5.4, second example, p. 7.
