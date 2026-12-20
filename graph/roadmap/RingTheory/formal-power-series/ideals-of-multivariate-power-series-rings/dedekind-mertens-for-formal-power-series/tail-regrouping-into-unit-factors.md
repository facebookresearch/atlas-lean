# Regrouping a series tail into unit factors

Let $R$ be a commutative Noetherian ring with identity, let $X$ be a formal indeterminate, and write $f=\sum_{i=0}^\infty b_iX^i\in R[[X]]$. Fix an integer $n\ge 0$. Suppose that for every integer $i>n$ there are chosen scalars $r_{ij}\in R$, indexed by $0\le j\le n$, with $b_i=\sum_{j=0}^n r_{ij}b_j$. For each integer $j$ with $0\le j\le n$, put $v_j=1+\sum_{i=n+1}^\infty r_{ij}X^{i-j}$. These series are units with constant coefficient $1$ and give the identity

$$f=\sum_{j=0}^n b_jX^jv_j.$$

Here scalars act as constant series.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Semirings and formal power series on a free monoid](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/semirings-and-formal-power-series.md)

## Proof depends on

- [Units of the power series ring](../../units-order-and-completion/unit-criterion.md)

## Sources

- N. Epstein and J. Shapiro, “A Dedekind–Mertens theorem for power series rings,” Proceedings of the American Mathematical Society 144 (2016), 917–924; arXiv:1402.1100v2 (8 October 2014), §2, proof of Lemma 2.2, p. 3.
