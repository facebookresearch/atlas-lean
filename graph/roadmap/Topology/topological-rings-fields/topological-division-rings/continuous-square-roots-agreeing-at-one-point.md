# Continuous square roots agreeing at one point

Let $X$ be a topological space and $S\subseteq X$ a preconnected set, meaning that $S$ cannot be partitioned into two nonempty relatively open sets. Let $K$ be a field with a topology in which singletons are closed, multiplication is jointly continuous and inversion is continuous at every nonzero point.

Suppose $f,g\colon X\to K$ are continuous on $S$ and satisfy

$$
f(x)^2=g(x)^2\quad\text{and}\quad g(x)\ne 0\qquad(x\in S).
$$

If $f(y)=g(y)$ at some $y\in S$, then $f(x)=g(x)$ for all $x\in S$.

## Sources

- The Mathlib Community, *mathlib4*, [`IsPreconnected.eq_of_sq_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Field.lean#L200-L207), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
