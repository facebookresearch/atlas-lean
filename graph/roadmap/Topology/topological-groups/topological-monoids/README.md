# Topological monoids

On a topological space $M$ equipped with a multiplication, joint continuity means that $(x,y)\mapsto xy$ is continuous from the product space $M\times M$ to $M$. A monoid carrying such a topology is a topological monoid; the definition of joint continuity itself does not require associativity or an identity.

## Idea

Separate continuity tests one factor at a time. Joint continuity allows both factors to vary, for instance when forming the square of a varying element.

## Statements

- [Joint continuity of multiplication (`ContinuousMul`)](joint-continuity-of-multiplication.md)

## In Mathlib

- [Every fixed natural power defines a continuous self-map of a topological monoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Monoid.lean#L807 "continuous_pow")
