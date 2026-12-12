# n-ary piecewise testable relations

Let $\Sigma$ be a finite alphabet and $n \ge 1$. Concatenation on $(\Sigma^*)^n$ is componentwise. An *$n$-ary piece language* is a relation

$$
(\Sigma^*)^n v_1 (\Sigma^*)^n \cdots v_k (\Sigma^*)^n,
$$

where $k \ge 0$ and each $v_i$ belongs to $(\Sigma \cup \{\varepsilon\})^n$. An *$n$-ary piecewise testable relation*, or *$n$-PTL*, is a finite Boolean combination of $n$-ary piece languages.

In each coordinate, an $n$-ary piece language requires the nonempty components of $v_1, \dots, v_k$ to occur in order as a scattered subword. It is therefore a product of unary piece languages, one per coordinate. For $n = 1$ this definition is exactly that of a piecewise testable language.

## Depends on

- [Piecewise testable languages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4, "Piece-wise testable languages" (definition of $n$-PTL).
