# Compact and bounded-set tests for local $L^p$

Fix $n\ge1$ and $1\le p<\infty$. For a Lebesgue-measurable $f$ on an open $\Omega\subseteq\mathbb R^n$, membership in $L^p_{\rm loc}(\Omega)$ means that $\int_K |f|^p\,dx<\infty$ for every compact $K\subseteq\Omega$.

On $\Omega=\mathbb R^n$, the following are equivalent:

1. $f\in L^p_{\rm loc}(\mathbb R^n)$.
2. $\int_{B(0,R)} |f|^p\,dx<\infty$ for each $0<R<\infty$.
3. $\int_A |f|^p\,dx<\infty$ for each bounded Lebesgue-measurable $A\subseteq\mathbb R^n$.

These are separate finiteness tests, not a uniform bound. For $f=1$, each ball integral is $|B(0,1)|R^n$, finite for each $R$ but unbounded as $R\to\infty$. The same is true for closed balls, so even the supremum over compact sets is infinite.

## Why the domain matters

The bounded-set test cannot replace the compact-set test on an arbitrary open domain. Let $\Omega=B(0,1)\setminus\{0\}$ and $f(x)=|x|^{-n/p}$. Every nonempty compact $K\subseteq\Omega$ has positive distance from zero, so $f$ is bounded on $K$ and $\int_K |f|^p\,dx<\infty$. Example 1.63(4) states this local membership for $1<p<\infty$; at $p=1$ it follows from the same compact-set argument (Remark 1.64(2)). Nevertheless $f\notin L^p(\Omega)$, even though $\Omega$ is bounded. Indeed $|f|^p=|x|^{-n}$. On each shell $2^{-j-1}\le|x|<2^{-j}$, $j\ge0$, its integral is at least $|B(0,1)|(1-2^{-n})$, independent of $j$. Thus the disjoint shells have infinite total integral. No value at the missing point enters the example.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): use Lebesgue volume in the standard coordinates on $\mathbb R^n$.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): $B(0,R)$ is the open Euclidean ball.
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): each open ball in the whole space has compact closure; every bounded set lies in some origin-centered open ball. Conversely compact sets are bounded and Lebesgue measurable.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): on a nonempty compact subset of the punctured ball, $x\mapsto |x|$ attains a strictly positive minimum. Thus $|x|^{-n/p}$ is bounded on a set of finite volume, also when $p=1$.
- [Monotonicity of the integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): restricting the nonnegative integrand to a smaller set cannot increase its integral.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): dilation by a positive radius multiplies ball volume by its $n$th power; subtract the two ball volumes to get the shell bound.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§1.8, Remarks 1.64(2–4), p. 32](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=35); [Definition 1.62 and Examples 1.63(1), (4), p. 31](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=34); [§1.1, Example 1.3, dyadic shell calculation, p. 2](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=5).

## Related topics

- [Characterization of $L^p$ membership via truncated integrals](truncated-integrals/mem-lp-iff-i-sup-lintegral-icc-inter-lt.md): the global membership criterion asks for a uniform bound on the truncation integrals.
- [Mem Lp Loc](../../../Biology/pattern-formation/morphogen-gradients-and-the-french-flag-model/part-03/morphogen-gradients-with-nonlinear-degradation/mem-lp-loc.md): the compact-set definition for $p=2$ on the real line; it does not state the bounded-set equivalence in arbitrary dimension.
