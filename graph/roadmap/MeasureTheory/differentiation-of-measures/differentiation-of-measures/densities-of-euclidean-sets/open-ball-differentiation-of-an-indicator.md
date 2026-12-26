# Open-ball differentiation of an indicator

**Theorem (Kinnunen, §2.5, opening paragraph, p. 53).** Let $n\ge 1$ and let $A\subseteq\mathbb R^n$ be Lebesgue measurable. Write $|\cdot|$ for Lebesgue measure, $B(x,r)$ for the open Euclidean ball centered at $x$ with radius $r>0$, and $\mathbf{1}_A$ for the function equal to $1$ on $A$ and $0$ elsewhere. For Lebesgue-almost every $x\in\mathbb R^n$,

$$
\lim_{r\downarrow 0}\frac{|A\cap B(x,r)|}{|B(x,r)|}=\mathbf{1}_A(x).
$$

The fraction is the average of $\mathbf{1}_A$ over $B(x,r)$, since its integral over that ball is $|A\cap B(x,r)|$.

## Depends on

- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../lebesgue-differentiation-theorem/ae-tendsto-average.md)
- [Positive volume of Euclidean open balls](positive-volume-of-euclidean-open-balls.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, opening paragraph, p. 53](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=56).
