# Integral decay over disjoint balls with shrinking radius bounds

Fix a positive integer $n$, a real exponent $0<s<n$, a threshold $\varepsilon>0$, and a Lebesgue-measurable function $f:\mathbb R^n\to\mathbb R$ with $\int_{\mathbb R^n}|f(y)|\,dy<\infty$. Assume the following absolute-continuity property: for each $\eta>0$ there is an $a>0$ such that $\int_V |f(y)|\,dy<\eta$ for every Lebesgue-measurable $V\subseteq\mathbb R^n$ of Lebesgue measure less than $a$. For each $0<\delta<1$, let $(B(x_{\delta,i},r_{\delta,i}))_{i\in I_\delta}$ be a pairwise disjoint family of open Euclidean balls indexed by a subset $I_\delta\subseteq\{1,2,\ldots\}$. Suppose that $0<r_{\delta,i}\le\delta$ and $\int_{B(x_{\delta,i},r_{\delta,i})}|f(y)|\,dy>\varepsilon r_{\delta,i}^s$ for every $0<\delta<1$ and $i\in I_\delta$. With $U_\delta=\bigcup_{i\in I_\delta} B(x_{\delta,i},r_{\delta,i})$, one has

$$
\lim_{\delta\downarrow0}\int_{U_\delta}|f(y)|\,dy=0.
$$

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Volume bound for disjoint balls with large local integrals](volume-bound-for-disjoint-balls.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University, 2026 edition, [§4.2, proof of Lemma 4.16, step (3), p. 102](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104).
