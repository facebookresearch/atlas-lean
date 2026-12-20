# The Minimum Discrete Complexity Problem

An instance of the *Minimum Discrete Complexity Problem* (MDCP) gives a positive integer $n$ in unary, a target $A\subseteq [n]=\{1,\ldots,n\}$, a family $\mathcal B$ of nonempty subsets of $[n]$, and an integer $s$. It is a yes-instance precisely when $D(A\mid\mathcal B)\le s$: at most $s$ binary unions, binary intersections and complements relative to $[n]$ suffice to construct $A$ from the given sets.

## Depends on

- [Discrete complexity of a set](discrete-complexity-of-a-set.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, [“NP-Hardness of Circuit Minimization for Multi-Output Functions”](https://doi.org/10.4230/LIPIcs.CCC.2020.22), CCC 2020, Definition 3, p. 22:4.
