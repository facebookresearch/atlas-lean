# Smoothness and differentiability of every finite order

Let $E$ and $F$ be normed vector spaces over the same nontrivially normed field $K$. Let $H$ and $J$ be topological spaces with models with corners $I\colon H\to E$ and $I'\colon J\to F$. Let $M$ and $N$ be topological spaces charted over $H$ and $J$, respectively.

For any map $g\colon M\to N$,

$$
g\text{ is of class }C^\infty \quad\Longleftrightarrow\quad
 g\text{ is of class }C^k\text{ for every }k\in\mathbb N.
$$

Both sides use the same models and preferred charts. At each point of $M$, the condition of class $C^k$ requires continuity there and $C^k$ regularity of the coordinate expression in the model vector spaces, taken within the range of $I$ at the corresponding point. Order zero means continuity. The symbol $\infty$ denotes smoothness, not analyticity. For an empty domain both conditions are vacuous.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`contMDiff_infty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean#L648-L649 "contMDiff_infty").
