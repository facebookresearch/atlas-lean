# Centered maximal function relative to a Radon measure

Let $\mu$ be a positive Radon measure on $\mathbb R^n$, $n\ge1$, and let $f$ be a real $\mu$-measurable function integrable in absolute value on compact sets. Write $C(x,r)=\{y\in\mathbb R^n:\lVert y-x\rVert\le r\}$. On the support $S$ of $\mu$, that is, at points $x$ for which every open ball about $x$ has positive $\mu$-measure, the centered maximal function is

$$
 M_\mu f(x)=\sup_{r>0}\frac{1}{\mu(C(x,r))}\int_{C(x,r)}|f(y)|\,d\mu(y).
$$

The supremum may be infinite. The measure in the denominator is the same one used in the integral.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§4.5, display introducing the centered maximal function before Theorem 4.36, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114); [§4.1, Definition 4.1, p. 86](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=89) (Radon outer measure), [Theorem 4.2, p. 87](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90) and [§4.2, proof of Lemma 4.16, p. 98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=101) (closed balls).
