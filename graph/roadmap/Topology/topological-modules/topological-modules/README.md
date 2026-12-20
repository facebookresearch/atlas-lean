# Topological modules

Let $M$ be a module over a topological ring $R$, with $M$ an additive topological group. Assume $a\cdot x\to0$ as $(a,x)\to(0,0)$, that $a\cdot x\to0$ as $a\to0$ for each fixed $x$, and that $a\cdot x\to0$ as $x\to0$ for each fixed $a$. Then scalar multiplication $R\times M\to M$ is jointly continuous everywhere.

## Idea

Expand $(a+h)\cdot(x+k)-a\cdot x$ into the two terms with one varying argument and the term $h\cdot k$. The three hypotheses control these three errors separately.

## Statements

- [Three tests at zero for continuous scalar multiplication (`ContinuousSMul.of_nhds_zero`)](three-tests-at-zero-for-continuous-scalar-multip.md)

## In Mathlib

- [Restricting a jointly continuous scalar action of a partially ordered topological semiring to nonnegative scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Module.lean#L25 "instContinuousSMulNonneg")
