# Equivalence in $k$-variable first-order logic

Let $k$ be a positive integer. The fragment $L^k$ of first-order logic with equality allows at
most $k$ distinct variable names in a formula, including bound variables. A name may be reused.
For finite structures $\mathcal A,\mathcal B$ over the same relational signature, write
$\mathcal A\equiv_L^k\mathcal B$ when they satisfy exactly the same $L^k$ sentences.

For tuples $\bar a,\bar b$ of the same length $s\le k$, the notation
$(\mathcal A,\bar a)\equiv_L^k(\mathcal B,\bar b)$ instead compares the truth of every
$L^k$ formula with $s$ free variables at the two tuples. For $s=0$ this is sentence equivalence.

## Depends on

- [Finite relational structures](../../../np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)
- [First-order logic on finite structures](../finite-model-theory/logics-on-finite-structures-as-query-languages.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §2, p. 4, definition of the fragment and equivalence before and after Theorem 2.1.
