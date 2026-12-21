# Bounded continuous functions

For a topological space $\alpha$ and a pseudometric space $\beta$, a bounded continuous function from $\alpha$ to $\beta$ is a continuous function $f$ for which there is a constant $C$ with $d(f(x),f(y))\le C$ for all $x,y$ in $\alpha$.

## Idea

Boundedness makes the supremum distance between two such functions finite, so they form a pseudometric space, a metric space when the target is one, in which convergence is uniform convergence.

## Statements

- [Bounded continuous functions (`BoundedContinuousFunction`)](bounded-continuous-functions.md)
- [The sup norm of a bounded continuous function (`BoundedContinuousFunction.norm_eq`)](the-sup-norm-of-a-bounded-continuous-function.md): Serves the main definition: it gives the norm used on these functions.

## In Mathlib

- [Bounded continuous functions into a C⋆-ring form a C⋆-ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Bounded/Star.lean#L87 "BoundedContinuousFunction.instCStarRing")
