# Valuations on rings and their support

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. For a multiplicative valuation $v:R\to M$, its **support** is the ideal

$$
 \operatorname{supp}(v)=\{r\in R:v(r)=0\}.
$$

Here $0$ denotes the absorbing element of $M$. The definition allows a one-element target, in which $0=1$.

## Idea

Elements of the support can be added to a representative without changing its value. This explains both why the valuation descends to a quotient by an ideal in the support and why quotienting out the whole support makes the induced support zero.

Related reading: [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md), [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md).

## Statements

- [The support ideal of a multiplicative valuation](support-ideal.md)
- [Multiplicative valuations on a ring](multiplicative-valuation.md)
- [Adding an element of the support does not change a value](translation-by-the-support.md)
- [The support of a pulled-back valuation](pullback-of-support.md)
- [Inducing a valuation on a quotient ring](induced-quotient-valuation.md)
- [Pullback from a quotient vanishes on its defining ideal](support-contains-the-kernel.md)
- [Pulling an induced quotient valuation back to the original ring](recover-the-upstairs-valuation.md)
- [Descending a pulled-back valuation recovers the quotient valuation](recover-the-downstairs-valuation.md)
- [The support ideal after passing to a quotient](support-after-quotienting.md)
- [Quotienting by the whole support gives zero support](zero-support-quotient.md)

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Definition 1.22 and Remarks 1.24–1.25, p. 7; Remark 4.4(2), p. 24.
- Peter Scholze and Jared Weinstein, [*Berkeley Lectures on p-adic Geometry*](https://people.mpim-bonn.mpg.de/scholze/Berkeley.pdf), Annals of Mathematics Studies 207, author PDF of 27 March 2020, Definition 2.3.1, p. 13, and Example 2.3.6, pp. 14–15.
