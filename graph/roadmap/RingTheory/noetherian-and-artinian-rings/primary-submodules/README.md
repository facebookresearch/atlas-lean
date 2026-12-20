# Primary submodules

Let $M$ be a module over a commutative semiring $R$. A submodule $S$ is primary if and only if $S\ne M$ and whenever $r x\in S$ for $r\in R$ and $x\in M$, either $x\in S$ or there exists a natural number $n$ such that $r^n y\in S$ for every $y\in M$.

## Idea

The power must work on every element of the module, not merely on the element that detected the problem. Taking the module to be the ring itself recovers the familiar ideal condition.

## Statements

- [The scalar-power test for a proper submodule (`Submodule.IsPrimary`)](the-scalar-power-test-for-a-proper-submodule.md)
