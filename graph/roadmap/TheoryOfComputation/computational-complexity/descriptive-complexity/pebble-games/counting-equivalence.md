# Equivalence in $k$-variable counting logic

Extend first-order logic with equality by quantifiers $\exists^{\ge n}x$:
$\exists^{\ge n}x\,\varphi$ holds if at least $n$ distinct elements assigned to $x$ make
$\varphi$ true, keeping the other assignments fixed. The bound $n$ is a natural number.
For an integer $k\ge 1$, restrict this language to formulas using at most $k$ distinct variable
names, free and bound together. This is $C^k$.

For finite structures $\mathcal A,\mathcal B$ of a common relational signature, write
$\mathcal A\equiv_C^k\mathcal B$ if the same $C^k$ sentences hold in both. With two tuples
$\bar a,\bar b$ of equal length $s\le k$, write $(\mathcal A,\bar a)\equiv_C^k(\mathcal B,\bar b)$
if all $C^k$ formulas with $s$ free variables agree at those tuples. The $C^k$-type of a tuple
is the set of those formulas it satisfies.

## Depends on

- [Finite relational structures](../../../np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)
- [Equivalence in $k$-variable first-order logic](variable-equivalence.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §2, pp. 4–5, counting quantifiers and equivalence around Theorem 2.2; §5, p. 20, types.
