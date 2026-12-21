# Volume bound for disjoint balls with large local integrals

Let $n$ be a positive integer, $0<s<n$, $0<\delta<1$, and $\varepsilon>0$. Let $f:\mathbb R^n\to\mathbb R$ be Lebesgue measurable with $\int_{\mathbb R^n}|f(y)|\,dy<\infty$. Let $(B(x_i,r_i))_{i\in I}$ be a pairwise disjoint family of open Euclidean balls, with $I\subseteq\{1,2,\ldots\}$, $0<r_i\le\delta$, and $\int_{B(x_i,r_i)}|f(y)|\,dy>\varepsilon r_i^s$ for every $i\in I$. Write $|A|$ for Lebesgue measure, $\omega_n=|B(0,1)|$, and $U=\bigcup_{i\in I}B(x_i,r_i)$. Then

$$
|U|\le \frac{\omega_n\delta^{n-s}}{\varepsilon}\int_{\mathbb R^n}|f(y)|\,dy.
$$

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University, 2026 edition, [§4.2, proof of Lemma 4.16, step (3), p. 102](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104).
