# Nonzero multiplicative functionals in the weak dual

Let $k$ be a commutative semiring with a topology making addition jointly continuous and multiplication by each fixed scalar continuous. Let $A$ be a possibly nonunital, nonassociative semiring, a $k$-module, and a topological space. Its character space consists of the nonzero continuous $k$-linear maps $\varphi:A\to k$ such that $\varphi(ab)=\varphi(a)\varphi(b)$ for all $a,b$. It is a subset of the weak dual, the continuous linear functionals with the topology of pointwise convergence.

## Idea

A character probes an algebra element by returning a scalar. Reversing the roles, one fixed element can be evaluated on every character, producing the function used in the Gelfand transform.

## Statements

- [Nonzero multiplicative functionals in the weak dual (`WeakDual.characterSpace`)](nonzero-multiplicative-functionals-in-the-weak-d.md)

## In Mathlib

- [The Gelfand algebra homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/CharacterSpace.lean#L220 "WeakDual.gelfandTransform") uses stronger assumptions than the character space alone: $k$ is a commutative topological ring with no zero divisors, and $A$ is a unital semiring and a $k$-algebra equipped with a topology. It sends $a\in A$ to the continuous function $\varphi\mapsto\varphi(a)$ on the character space.
