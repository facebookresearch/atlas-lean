# Piecewise-testable separability of ordered multi-pushdown languages is decidable

Given two ordered multi-pushdown automata $A_I$ and $A_E$ over the same input alphabet, it is decidable whether there is a piecewise testable language $S$ such that

$$
L(A_I) \subseteq S \quad\text{and}\quad S \cap L(A_E) = \emptyset.
$$

The source obtains this by combining the full-trio closure properties of ordered multi-pushdown languages with their effectively computable semilinear Parikh images and the characterization of piecewise-testable separability by the diagonal problem. It gives no complexity bound; it notes that the precise complexity is open already for one-stack OMPAs, that is, for context-free languages.

## Depends on

- [Ordered multi-pushdown automata and languages](ordered-multi-pushdown-automata-and-languages.md)
- [Piecewise testable languages](../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/varieties-and-algebraic-characterizations/piecewise-testable-languages.md)
- [Separability of straight-line string-constraint solution relations](separability-of-straight-line-string-constraint-solution-relations.md)

## Proof depends on

- [Ordered multi-pushdown languages form a full trio](ordered-multi-pushdown-languages-form-a-full-trio.md)
- [Ordered multi-pushdown languages have effectively computable semilinear Parikh images](ordered-multi-pushdown-languages-have-effectively-computable-semilinear-parikh-images.md)
- [Piecewise-testable separability is equivalent to the diagonal problem for full trios](piecewise-testable-separability-is-equivalent-to-the-diagonal-problem-for-full-trios.md)

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4, Lemmas 3–5, Theorem 6 and Remark 7 (decidability and the open complexity); full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendices C.1–C.2 (proofs of the OMPA-specific prerequisites).
