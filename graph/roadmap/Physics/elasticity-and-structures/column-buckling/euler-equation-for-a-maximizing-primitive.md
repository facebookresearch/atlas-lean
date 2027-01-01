# Euler equation for a maximizing primitive

Let $L>0$ and work in real $L^2(0,L)$ with Lebesgue measure. Suppose the map $T$ given by

$$
(Tg)(x)=\int_0^x g(t)\,dt,\qquad 0\le x\le L,
$$

is bounded from this space to itself. Write $\|g\|_2^2=\int_0^L g(t)^2\,dt$ and set

$$
M=\sup\{\|Tg\|_2^2:g\in L^2(0,L),\ \|g\|_2\le 1\}.
$$

If $f\in L^2(0,L)$ satisfies $\|f\|_2=1$ and $\|Tf\|_2^2=M$, then

$$
M f(x)=\int_x^L (Tf)(t)\,dt
\qquad\text{for almost every }x\in(0,L).
$$

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Bounded linear operator between normed spaces](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Fermat's theorem at a local maximum](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [Fubini's theorem on a triangle](../../../MeasureTheory/real-functions/absolutely-continuous-functions/integral-mul-integral-swap.md)
- [Hölder's inequality for integrals](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Informally uses

- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): Boyd differentiates integrals for general exponents.

## Sources

- David W. Boyd, [*Best constants in a class of integral inequalities*](https://msp.org/pjm/1969/30-2/pjm-v30-n2-p03-p.pdf#page=6), *Pacific Journal of Mathematics* 30 (1969), §§1–2, (1)–(3) and (6), pp. 368–369; Lemma 2(b), (19), p. 371, and (30)–(34), pp. 374–375. Here $a=0$, $b=L$, $p=r=2$, $q=0$, both weights are one and the kernel is $\mathbf{1}_{\{0\le t\le x\}}$. The multiplier in (19) is Boyd's $K^*$, denoted by $M$ above.
