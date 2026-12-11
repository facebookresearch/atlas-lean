# Differentiation over regularly shrinking sets

Let $f$ be a real locally Lebesgue-integrable function on $\mathbb R^n$, $n\ge1$. Let $x$ be a Lebesgue point in the following sense: for some real $a_x$, the averages of $|f-a_x|$ over the open balls $B(x,r)$ tend to zero as $r\downarrow0$. For every sequence of measurable sets $A_i$ shrinking regularly to $x$,

$$
\lim_{i\to\infty}\frac{1}{|A_i|}\int_{A_i}|f(y)-a_x|\,dy=0,
\qquad
\lim_{i\to\infty}\frac{1}{|A_i|}\int_{A_i}f(y)\,dy=a_x.
$$

The second limit equals the limit of the centered ball averages of $f$; it need not equal a value assigned to this particular representative at $x$.

## Depends on

- [Regular shrinking to a point](regular-shrinking-to-a-point.md): use one bound for the ratio of enclosing-ball volume to set volume throughout the sequence.
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): local integrability requires absolute integrability on compact subsets.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): all enclosing balls are open Euclidean balls centered at the specified point.

## Proof depends on

- [Monotonicity of the integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): write $B_i=B(x,r_i)$. Since the absolute deviation is nonnegative, its integral on $A_i$ is at most its integral on $B_i$. The inequality $|B_i|\le C|A_i|$ bounds its average on $A_i$ by $C$ times its average on $B_i$, which tends to zero.
- [Norm of an integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): the absolute difference of the signed average from $a_x$ is at most the average of $|f-a_x|$; the same estimate on balls gives the centered limit.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=54), Department of Mathematics, Aalto University, 2026, §2.3, Theorem 2.31 and Remark 2.32(1), printed p. 51; the representative-independent Lebesgue-point convention is Definition 2.26 and Remarks 2.27, pp. 48–49.

## Related topics

- [Almost every point is a Lebesgue point, for doubling measures](../lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md): an almost-everywhere conclusion for appropriate closed balls of a doubling measure, rather than a comparison for every regularly shrinking measurable sequence at a specified Lebesgue point.
