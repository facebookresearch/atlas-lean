# A ray direction propagates throughout a closed convex set

Let $C \subseteq \mathbb{R}^3$ be closed and convex, and let $e \in \mathbb{R}^3$ be a unit vector.
Suppose some $a \in C$ satisfies $a + s e \in C$ for all real $s \ge 0$. Then $x + t e \in C$ for
all $x \in C$ and all real $t \ge 0$. A unit vector with this property is called a recession
direction of $C$.

If $C$ is empty, the claim holds vacuously; for $t = 0$, $x + 0 \cdot e = x \in C$ immediately.

## Depends on

- [Convexity as a condition on the whole set](../../convex-set.md)

## Proof depends on

- [Convex-combination points along a ray converge to the shifted point](convex-combination-ray-points-converge.md):
  produces points in $C$ converging to $x + t e$, and closedness of $C$ puts the limit in $C$.

## Sources

The theorem and its proof are derived here. The reference below concerns a half-line in a strictly
convex region bounded by a noncompact smooth surface.

- A. Petrunin and S. Zamora Barrera,
  [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7),
  arXiv:2012.11814v7, §12D, Exercise 12.17(a), pp. 108–109, with its semisolution, p. 197
  (not read; unverified).
