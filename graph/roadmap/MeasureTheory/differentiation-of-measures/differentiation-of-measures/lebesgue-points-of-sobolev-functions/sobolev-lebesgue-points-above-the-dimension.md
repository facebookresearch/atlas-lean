# Sobolev Lebesgue points above the dimension

Let $n<p<\infty$ and let $u\in W^{1,p}(\mathbb R^n)$ be real. At every $x\in\mathbb R^n$, the averages of $u$ over the open balls $B(x,r)$ converge to a finite value $u^*(x)$ as $r\downarrow0$. The function $u^*$ is continuous and equals $u$ Lebesgue-almost everywhere. Every $x$ is a Lebesgue point with this representative value:

$$
\lim_{r\downarrow0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|u(y)-u^*(x)|\,dy=0,
$$

where $|B(x,r)|$ is Lebesgue volume.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Sobolev representative from ball averages](sobolev-representative-from-ball-averages.md): gives the average representative and Lebesgue points off sets of zero inhomogeneous capacity, with continuity off open sets of arbitrarily small capacity.
- [Positive point capacity for Sobolev exponents above the dimension](../../../../Analysis/potential-theory/capacity-and-asymmetry/inhomogeneous-sobolev-capacity-balls-and-points/positive-sobolev-capacity-of-a-point-above-the-dimension.md)
- [Sobolev quasicontinuity is continuity above the dimension](sobolev-quasicontinuity-is-continuity-above-the-dimension.md)

## Expansion


Positive point capacity at the origin gives a uniform singleton bound by translation invariance. The quasicontinuity lemma uses this bound to give continuity everywhere, and monotonicity makes the capacity-zero exceptional sets for convergence of the averages and for the Lebesgue-point conclusion empty. The linked positive point capacity result (§4.2, Lemma 4.14, pp. 100–101) and general ball-average representative theorem (§4.4, Theorem 4.31, pp. 111–114) remain planned.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.4, Remark 4.32(2), p. 114](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=117); [§4.2, Lemma 4.14 and proof, pp. 100–101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103) for singleton capacity, with the full-energy convention of [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
