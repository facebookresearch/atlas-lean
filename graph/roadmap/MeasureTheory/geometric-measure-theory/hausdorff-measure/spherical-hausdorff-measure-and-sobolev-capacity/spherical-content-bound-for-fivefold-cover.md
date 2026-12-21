# Spherical content bound for a fivefold ball cover

Let $n$ be a positive integer, $0<s<n$, $0<\delta<1$, and $\varepsilon>0$. Let $f:\mathbb R^n\to\mathbb R$ be Lebesgue measurable with $\int_{\mathbb R^n}|f(y)|\,dy<\infty$. Let $(B(x_i,r_i))_{i\in I}$ be pairwise disjoint open Euclidean balls indexed by $I\subseteq\{1,2,\ldots\}$ such that $0<r_i\le\delta$ and $\int_{B(x_i,r_i)}|f(y)|\,dy>\varepsilon r_i^s$ for all $i\in I$. Suppose $A\subseteq\bigcup_{i\in I}B(x_i,5r_i)$; no measurability of $A$ is required. For $\rho>0$, let $\mathcal S^s_\rho(A)$ be the infimum of the sums of the $s$-powers of the radii of finite or countable open-ball covers of $A$ whose radii are positive and at most $\rho$. Then

$$
\mathcal S^s_{5\delta}(A)\le \frac{5^s}{\varepsilon}\int_{\bigcup_{i\in I}B(x_i,r_i)}|f(y)|\,dy.
$$

## Depends on

- [Spherical Hausdorff measure from ball radii](spherical-hausdorff-measure-from-ball-radii.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University, 2026 edition, [§4.2, Definition 4.15, p. 101, and proof of Lemma 4.16, step (3), p. 102](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104).
