# Local maximum modulus principle on a complex manifold

Let $E$ and $F$ be complex normed vector spaces, let $I$ be a model with corners on $E$ without boundary (its range is all of $E$), and let $M$ be a $C^1$ manifold over $\mathbb{C}$ modelled on $I$. Let $f:M\to F$ and $c\in M$. Suppose that $f$ is complex differentiable, in the manifold sense with respect to $I$ and the trivial model on $F$, at every point of some neighbourhood of $c$, and that $y\mapsto\|f(y)\|$ has a local maximum at $c$, that is $\|f(y)\|\le\|f(c)\|$ for all $y$ near $c$. Then $\|f(y)\|=\|f(c)\|$ for all $y$ in some neighbourhood of $c$.

No finite-dimensionality, completeness or Hausdorff assumption is made on $E$, $F$ or $M$.

## Sources

- Mathlib, [`Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Complex.lean#L55 "Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax").
