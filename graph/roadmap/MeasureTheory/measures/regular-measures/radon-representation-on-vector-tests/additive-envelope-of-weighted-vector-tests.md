# Additive envelope of weighted vector tests

Let $L:C_c(\mathbb R^n;\mathbb R^m)\to\mathbb R$ be real linear and locally bounded, and let $\mu$ be its variation measure obtained from unit tests supported in open sets. For a nonnegative scalar $f\in C_c(\mathbb R^n;\mathbb R)$ define

$$
 \nu(f)=\sup\{|L(g)|:g\in C_c(\mathbb R^n;\mathbb R^m),\ |g(x)|\le f(x)\text{ for every }x\}.
$$

The envelope is monotone, additive and nonnegatively homogeneous on this cone: for $f,h\ge0$ and $a\ge0$, $\nu(f+h)=\nu(f)+\nu(h)$ and $\nu(af)=a\nu(f)$. Its value is $\nu(f)=\int_{\mathbb R^n} f\,d\mu$.

## Depends on

- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md): the variation measure of the functional.
- [Compact-by-compact bounds on vector tests](compact-by-compact-bounds-on-vector-tests.md)
- [Regular measure](../radon-measures/regular.md)
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on


- [Variation measure from unit tests on open sets](variation-from-unit-tests-on-open-sets.md): the open-set suprema give upper bounds on localized tests and admit unit tests arbitrarily close to those bounds.
- [Urysohn's lemma](../../../../Topology/general-topology/urysohn-lemma.md): cutoffs between zero and one localize nonnegative scalar weights on finitely many level strips.
- [Level-strip bounds for the weighted envelope](weighted-envelope-strip-bounds.md)
- [Level-strip bounds for the integral of a weight](integral-level-strip-bounds.md)

## Expansion

Choose finitely many disjoint open level strips covering the positive set of the weight up to variation-measure zero, with the largest gap between successive levels tending to zero and the top level bounded. Construct compact cores and continuous cutoffs in the strips that meet both the individual envelope-deficit bounds and the measure bound for the remaining positive-weight region. Apply the two strip estimates and let the mesh and cutoff errors tend to zero to identify the envelope with the integral.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.2, Theorem 5.6, proof steps (4–6), p. 127](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=130) and [completion of step (6), p. 128](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=131).
