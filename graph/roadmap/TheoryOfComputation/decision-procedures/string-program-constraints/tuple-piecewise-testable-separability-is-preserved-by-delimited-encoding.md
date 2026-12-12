# Tuple piecewise-testable separability is preserved by delimited encoding

Let $\Psi_I$ and $\Psi_E$ be two source-normal-form straight-line formulas over the same ordered variables $x_1, \dots, x_n$ and alphabet $\Sigma$, and let $\# \notin \Sigma$ be a fresh delimiter. Let $A_I$ and $A_E$ be ordered multi-pushdown automata whose languages are exactly the $\#$-delimited encodings of $L(\Psi_I)$ and $L(\Psi_E)$, respectively. Then

$$
\Psi_I \text{ and } \Psi_E \text{ are } n\text{-PTL-separable}
\quad\Longleftrightarrow\quad
L(A_I) \text{ and } L(A_E) \text{ are PTL-separable}.
$$

Intersect a word separator with the encoding slice $\Sigma^*\#\Sigma^*\#\cdots\#\Sigma^*$ having exactly $n-1$ delimiters. A piece pattern may contain fewer delimiters and can then match across several different choices of blocks; there are only finitely many such choices. Its restriction to the slice is therefore a finite union of languages $L_1\#\cdots\#L_n$, with each $L_i$ a unary piece language. Finite Boolean combinations translate coordinatewise after this finite union is taken, and every complement is relative to the encoding slice, corresponding to complement inside $(\Sigma^*)^n$. This gives both directions of the equivalence.

## Depends on

- [Separability of straight-line string-constraint solution relations](separability-of-straight-line-string-constraint-solution-relations.md)
- [$n$-ary piecewise testable relations](n-ary-piecewise-testable-relations.md)
- [Ordered multi-pushdown automata and languages](ordered-multi-pushdown-automata-and-languages.md)
- [Piecewise testable languages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4.1, Lemma 10; full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendix C.4 (both directions of the delimiter translation).
