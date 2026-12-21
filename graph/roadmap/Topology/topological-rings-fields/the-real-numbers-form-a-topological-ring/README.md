# The real numbers form a topological ring

With its usual topology and ring structure, $\mathbb R$ is a topological ring. Addition and multiplication are jointly continuous maps $\mathbb R^2\to\mathbb R$ for the product topology, and negation is continuous on $\mathbb R$.

## Idea

Controlling a product requires controlling both inputs near the chosen pair. Unlike addition, multiplication need not have a single tolerance that works everywhere on the plane.

## Statements

- [Continuity of the real ring operations (`instIsTopologicalRingReal`)](continuity-of-the-real-ring-operations.md)

## In Mathlib

- [Uniform continuity of real addition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Ring/Real.lean#L40 "Real.uniformContinuous_add")
- [Uniform continuity of real negation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Ring/Real.lean#L47 "Real.uniformContinuous_neg")
