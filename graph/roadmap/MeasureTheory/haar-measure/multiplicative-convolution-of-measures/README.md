# Multiplicative convolution of measures

Let $M$ be a monoid with a measurable space structure and let $\mu,\nu$ be measures on $M$. Their multiplicative convolution is the pushforward of the product measure $\mu\times\nu$ by the map $(x,y)\mapsto xy$, in that order. If $\nu$ is not s-finite (not a countable sum of finite measures), the product measure is defined to be zero, so the convolution is also zero. Measurability of multiplication is not assumed in the definition. Mathlib uses its total pushforward: if multiplication is not almost everywhere measurable for the product measure, the fallback is zero for a zero product measure and a Dirac mass at a chosen point otherwise. If either input measure is zero, the convolution is zero.

## Idea

For two independent random elements with laws $\mu$ and $\nu$ and measurable multiplication, convolution gives the law of their product. The order of the factors matters on a noncommutative monoid.

## Statements

- [Pushing a product measure forward by multiplication](pushing-a-product-measure-forward-by-multiplicat.md)
