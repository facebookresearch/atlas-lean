# Riesz rearrangement inequality in three dimensions

Let $f,g,h:\mathbb R^3\to[0,\infty)$ be measurable, each with superlevel sets
of finite volume at every strictly positive height. Denote their symmetric
decreasing rearrangements by $f^*,g^*,h^*$. Then

$$
\int_{\mathbb R^3}\int_{\mathbb R^3} f(x)g(x-y)h(y)\,dy\,dx
\le
\int_{\mathbb R^3}\int_{\mathbb R^3} f^*(x)g^*(x-y)h^*(y)\,dy\,dx.
$$

Both sides are nonnegative Lebesgue integrals, possibly infinite, with
$0\cdot\infty=0$.

## Depends on

- [Symmetric decreasing rearrangement](symmetric-decreasing-rearrangement.md)
- [Nonnegative Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [The integral from upper level sets](../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md)
- [Interchange of nonnegative integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Separate the inequality for three indicators of sets of finite volume from
passage to arbitrary functions by integration over the three heights.

Source check: verify the hypotheses on all three functions and whether the integrals may be infinite.

## Sources

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., American Mathematical Society (2001), Theorem 3.7 (not read; unverified).
