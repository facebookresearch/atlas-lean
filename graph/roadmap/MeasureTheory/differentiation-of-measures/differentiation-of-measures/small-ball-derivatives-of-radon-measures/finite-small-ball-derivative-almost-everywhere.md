# Finite small-ball derivative almost everywhere

Let $\mu$ and $\nu$ be positive Radon measures on $\mathbb R^n$. For $\mu$-almost every $x$, the lower and upper derivatives of $\nu$ with respect to $\mu$ agree and are finite. Thus the limit

$$
D_\mu\nu(x)=\lim_{r\downarrow0}\frac{\nu(C(x,r))}{\mu(C(x,r))}
$$

exists as a finite number at those points, where $C(x,r)=\{y:|y-x|\le r\}$. The convention that both envelopes are infinite if some denominator ball has zero mass is part of this statement.

## Depends on

- [Upper and lower small-ball derivatives](upper-and-lower-small-ball-derivatives.md)
- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Comparison of outer measures by small-ball derivatives](comparison-of-outer-measures-by-small-ball-derivatives.md): on a bounded ball, apply both comparisons to the set where two positive rationals separate the envelopes, and then bound the mass of each upper-derivative level set at threshold $i$ before letting $i$ tend to infinity.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): bounded closed balls have finite mass for both Radon measures.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the countable unions over rational thresholds and over the ball exhaustion preserve nullity.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.2, Theorem 4.19 and proof, pp. 99–101](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=102); [§4.2, Definition 4.14, p. 97](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100) for existence and finiteness.
