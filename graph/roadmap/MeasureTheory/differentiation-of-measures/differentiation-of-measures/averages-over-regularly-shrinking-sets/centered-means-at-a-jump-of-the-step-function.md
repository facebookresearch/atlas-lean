# Centered means at a jump of the step function

On the real line set $H(y)=0$ for $y<0$, $H(0)=1/2$, and $H(y)=1$ for $y>0$. Then at every $x\in\mathbb R$,

$$
\lim_{r\downarrow0}\frac{1}{2r}\int_{x-r}^{x+r}H(y)\,dy=H(x).
$$

Nevertheless zero is not a Lebesgue point: there is no $a\in\mathbb R$ for which the centered averages of $|H-a|$ tend to zero there.

## Depends on

- [Lebesgue measure on the real line](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): a centered interval of radius $r$ has Lebesgue length $2r$.
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): a Lebesgue point is tested by averages of absolute deviations of a locally integrable function.

## Proof depends on

- [Integral of a constant](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): at zero the two half intervals have equal length. Their contributions to the average of $|H-a|$ give $(|a|+|1-a|)/2$, which is positive for every real $a$. The analogous average of $H$ equals $1/2$; away from zero the function is constant on sufficiently small intervals.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=52), Department of Mathematics, Aalto University, 2026, §2.3, Example 2.28, printed p. 49; see Definition 2.26, p. 48, for the absolute-deviation criterion.

## Related topics

- [Differentiation over regularly shrinking sets](differentiation-over-regularly-shrinking-sets.md): regular shrinking gives convergence at a Lebesgue point, not a criterion using only the signed centered averages.
