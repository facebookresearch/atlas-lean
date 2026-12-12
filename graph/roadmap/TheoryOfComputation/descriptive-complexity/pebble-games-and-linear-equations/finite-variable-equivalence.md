# Equivalence in finite-variable logic with or without counting

Fix a positive integer $k$ and a finite relational signature. Write $L^k$ for first-order formulas with equality using at most $k$ distinct variables, which may be rebound. Write $C^k$ for the corresponding fragment in which one may also form $\exists^{\ge n}x\,\varphi$: at least $n$ distinct elements satisfy $\varphi$ when substituted for $x$.

For finite structures $A,B$ of this signature, $A\equiv_L^k B$ means that $A$ and $B$ satisfy the same $L^k$ sentences; $A\equiv_C^k B$ is defined using $C^k$ instead. For tuples of length $s\le k$, agreement means that the two assignments satisfy the same formulas with free variables among the $s$ designated variables.

## Depends on

- [Finite relational structures](../../np-completeness/satisfiability/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §2, pp. 4–5.
