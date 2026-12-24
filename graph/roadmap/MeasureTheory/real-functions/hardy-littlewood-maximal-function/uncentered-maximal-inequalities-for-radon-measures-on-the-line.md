# Uncentered maximal inequalities for Radon measures on the line

Let $\mu$ be any positive Radon measure on $\mathbb R$. For a locally $\mu$-integrable real function $f$, take the supremum of the averages of $|f|$ over all bounded open intervals containing $x$, not just those with midpoint $x$:

$$
\mathcal M_\mu f(x)=\sup_{a<x<b,\;\mu((a,b))>0}\frac{1}{\mu((a,b))}\int_{(a,b)} |f|\,d\mu .
$$

Every such interval has finite measure. Omit zero-mass intervals and take an empty supremum to be zero. Use the *same open interval* in the numerator, denominator and containment condition: an atom strictly inside counts, and an atom at either endpoint does not.

**Weak estimate.** There is an absolute constant $A$ such that for every $f\in L^1(\mu)$ and $t>0$,

$$
\mu\{x:\mathcal M_\mu f(x)>t\}\le \frac{A}{t}\int_{\mathbb R}|f|\,d\mu.
$$

**Strong estimate.** For each $1<p<\infty$ there is $C_p<\infty$, independent of $\mu$, such that for every $f\in L^p(\mu)$,

$$
\|\mathcal M_\mu f\|_{L^p(\mu)}\le C_p\|f\|_{L^p(\mu)}.
$$

Neither estimate assumes a doubling bound for $\mu$.

## Depends on

- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): bounded open intervals are the positive-radius open balls on the real line.
- [The space $L^p$ of a measure](../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lower Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof sketch

Kinnunen states both line estimates in Remark 4.37 without a proof there. The following argument verifies them independently.

**Weak estimate.** The strict superlevel set $E_t$ is the union of the open intervals whose average exceeds $t$. Cover a compact $K\subset E_t$ by finitely many such intervals and discard intervals until none can be removed while still covering $K$. No point lies in three retained intervals: among any three with a common point, the interval with the leftmost endpoint and the one with the rightmost endpoint together cover the third. If one interval has both extreme endpoints, it alone contains the others. Either case contradicts minimality. Consequently

$$
t\mu(K)\le t\sum_I\mu(I)\le\sum_I\int_I |f|\,d\mu\le 2\int_{\mathbb R}|f|\,d\mu .
$$

The last bound counts intervals at each point, including at atoms; it does not enlarge any interval. Inner regularity on the open set $E_t$ gives the weak estimate.

**Strong estimate.** For each $t>0$ split $|f|$ at height $t/2$. The part at most $t/2$ has every average at most $t/2$. The upper part $h_t=|f|\mathbf 1_{\{|f|>t/2\}}$ is integrable since $h_t\le(t/2)^{1-p}|f|^p$. Subadditivity of the supremum of averages now gives $E_t\subseteq\{\mathcal M_\mu h_t>t/2\}$. Applying the weak estimate to $h_t$ yields

$$
\mu(E_t)\le \frac{2A}{t}\int_{\{|f|>t/2\}} |f|\,d\mu .
$$

For the nonnegative, possibly infinite $\mathcal M_\mu f$, write its $p$th power as the integral of $p t^{p-1}$ from zero to its value. Tonelli then expresses its integral over the line in terms of the strict superlevel masses $\mu(E_t)$; $\mu$ is $\sigma$-finite since every compact interval has finite mass. Insert the preceding tail bound and interchange the two nonnegative integrals. At each $y$ the inner integral is $\int_0^{2|f(y)|}t^{p-2}\,dt=(2|f(y)|)^{p-1}/(p-1)$. Thus the layer-cake integral for $\|\mathcal M_\mu f\|_p^p$ is bounded by a constant depending only on $p$ times $\int |f|^p\,d\mu$.

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md): pass from the witnessing intervals to a finite cover of the compact set.
- [Countable subadditivity of a measure](../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): bound the mass of the compact set by the sum of the interval masses.
- [Layer-cake formula for powers](../../integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): slicing the power integral at height $t$ gives its distribution integral; the endpoint at a single height does not change the inner Lebesgue integral.
- [Tonelli's theorem for iterated integrals](../../integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): exchange the nonnegative height and space integrals.

## Expansion

Supply the undilated interval-selection lemma used in the independent proof of Remark 4.37: from a finite cover of a compact subset of the line by open intervals, select original intervals still covering it with pointwise multiplicity at most two.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.5, Remark 4.37, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114) (uncentered line assertions; Theorem 4.36 immediately above is centered). The open-ball convention for uncentered averages is [§2.1, Remark 2.2(4), p. 34](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=37). Compare [§2.2, Lemma 2.20 and Theorem 2.22, pp. 44–45](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=47) for the distribution formula and truncation argument in the centered Lebesgue setting.
