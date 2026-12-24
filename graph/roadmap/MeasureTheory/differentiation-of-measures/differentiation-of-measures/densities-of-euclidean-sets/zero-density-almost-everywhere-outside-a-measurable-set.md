# Zero density almost everywhere outside a measurable set

**Lemma (Kinnunen, §2.5, opening density formulas, p. 53).** Let $n\ge 1$ be an integer and let $A\subseteq\mathbb R^n$ be Lebesgue measurable. Write $|\cdot|$ for Lebesgue measure and $B(x,r)$ for the Euclidean open ball centered at $x$ of radius $r>0$. For Lebesgue-almost every $x\in\mathbb R^n\setminus A$,

$$
\lim_{r\to 0^+}\frac{|A\cap B(x,r)|}{|B(x,r)|}=0.
$$

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../lebesgue-differentiation-theorem/ae-tendsto-average.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, opening density formulas, p. 53](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=56) (apply Lebesgue differentiation to the indicator of $A$, which vanishes on the complement).
