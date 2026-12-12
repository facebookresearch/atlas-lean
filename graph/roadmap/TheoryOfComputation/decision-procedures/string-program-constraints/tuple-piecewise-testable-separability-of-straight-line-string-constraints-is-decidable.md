# Tuple piecewise-testable separability of straight-line string constraints is decidable

Let $\Sigma$ be a finite alphabet and $n \ge 1$. Given two source-normal-form straight-line formulas $\Psi_I$ and $\Psi_E$ over the same ordered variables $x_1, \dots, x_n$, it is decidable whether there is an $n$-ary piecewise testable relation $S$ such that

$$
L(\Psi_I) \subseteq S \quad\text{and}\quad S \cap L(\Psi_E) = \emptyset.
$$

The result is for the full $n$-PTL class of finite Boolean combinations, not only its positive fragment. The source proves decidability but gives no complexity bound and explicitly leaves the precise complexity open.

## Depends on

- [Separability of straight-line string-constraint solution relations](separability-of-straight-line-string-constraint-solution-relations.md)
- [$n$-ary piecewise testable relations](n-ary-piecewise-testable-relations.md)

## Proof depends on

- [Ordered multi-pushdown automata encode straight-line solution relations](ordered-multi-pushdown-automata-encode-straight-line-solution-relations.md)
- [Tuple piecewise-testable separability is preserved by delimited encoding](tuple-piecewise-testable-separability-is-preserved-by-delimited-encoding.md)
- [Piecewise-testable separability of ordered multi-pushdown languages is decidable](piecewise-testable-separability-of-ordered-multi-pushdown-languages-is-decidable.md)

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): abstract and Section 1 (the complexity is open), and Section 4.1, Theorem 11 (decidability of $n$-PTL separability for SL formulas).
