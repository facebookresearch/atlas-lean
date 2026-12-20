# Zero capacity of an exceptional set for scaled local averages

Take $1<p<\infty$ and $f\in L^p(\mathbb R^n)$. For the open ball $B(x,r)$ of Lebesgue volume $|B(x,r)|$, set

$$
E=\left\{x\in\mathbb R^n:\limsup_{r\downarrow0}
\frac{r^p}{|B(x,r)|}\int_{B(x,r)}|f(y)|^p\,dy>0\right\}.
$$

Then $\operatorname{Cap}_p(E)=0$.

Use the full-energy capacity: $\operatorname{Cap}_p(A)$ is the infimum of

$$
\int_{\mathbb R^n}\bigl(|v(y)|^p+|\nabla v(y)|^p\bigr)\,dy
$$

over real $v\in W^{1,p}(\mathbb R^n)$ with $v\ge1$ Lebesgue-almost everywhere on some open neighborhood of $A$. Here $\nabla v$ is the weak gradient with its Euclidean norm; if the admissible class is empty, the infimum is $+\infty$.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): defines the real powers appearing in the statement.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): capacity is defined by an infimum in the extended nonnegative reals.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../lebesgue-differentiation-theorem/ae-tendsto-average.md): ordinary differentiation of the integrable function $|f|^p$ first gives Lebesgue nullity.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): countable subadditivity, applied to the Sobolev capacity once its outer-measure property is established, combines exceptional sets for positive thresholds.

## Expansion

Supply the disjoint-ball selection with fivefold dilates, the Sobolev capacity bound on small balls and its outer-measure property, and the absolute-continuity estimate for the integral used in Lemma 4.30 (pp. 110–111).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.4, Lemma 4.30 and proof, pp. 110–111](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=113); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), [Theorem 4.4, pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97) and [§4.2, Lemma 4.11, p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102).
