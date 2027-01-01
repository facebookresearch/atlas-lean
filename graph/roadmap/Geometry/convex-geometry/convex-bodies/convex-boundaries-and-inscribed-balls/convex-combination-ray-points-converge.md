# Convex-combination points along a ray converge to the shifted point

Let $C \subseteq \mathbb{R}^3$ be a convex set, let $x, a \in C$, and let $e \in \mathbb{R}^3$ be
a vector such that $a + s e \in C$ for every real $s \ge 0$. For any real $t \ge 0$ and any real
$s > 0$ with $s \ge t$, define

$$
y_s = \left(1 - \frac{t}{s}\right) x + \frac{t}{s}(a + s e).
$$

Then $y_s \in C$ for every real $s > 0$ with $s \ge t$, and $y_s \to x + t e$ as $s \to \infty$.

When $t = 0$, every $y_s$ equals $x \in C$ and converges to $x = x + 0 \cdot e$. When $e$ is a
unit vector, $y_s$ lies on the segment from $x$ to $a + s e$ and satisfies
$y_s - (x + t e) = \frac{t}{s}(a - x)$, so its distance to $x + t e$ tends to $0$ as
$s \to \infty$.

## Depends on

- [Convexity as a condition on the whole set](../../convex-set.md)

## Proof depends on

None.

## Sources

- The statement and its proof are derived here.
