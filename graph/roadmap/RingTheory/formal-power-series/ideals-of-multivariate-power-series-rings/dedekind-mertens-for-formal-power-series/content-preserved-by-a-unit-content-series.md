# Multiplication by a series of unit content preserves content

Let $R$ be commutative and Noetherian. If the coefficients of $f\in R[[X]]$ generate the entire ring $R$, then

$$c(fg)=c(g)\qquad\text{for every }g\in R[[X]].$$

The hypothesis is $c(f)=R$; it does not require $f$ to have a multiplicative inverse.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [The coefficient content of a formal power series](coefficient-content.md)

## Proof depends on

- [Content estimates for the sum and product of two series](sum-and-product-estimates.md)
- [Product coefficients when the right factor has coefficients in a left ideal](right-factor-coefficients-in-an-ideal.md), with the ideal $c(g)$.
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../../../noetherian-and-artinian-rings/lasker-noether-theorem.md)
- [The second content lies in each primary component of the product content](content-in-a-primary-component.md)
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Expansion

Assemble the reverse inclusion by transporting a finite primary decomposition of $c(fg)$ to the component test. Handle $c(fg)=R$ without choosing a component. For a proper product content, pass from the individual containments to the intersection in $R$, keeping the primary extension argument in the one-variable series ring separate. For the forward inclusion, convert the coefficient bound to a bound on the generated ideal.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, Proposition 2.1 and its primary-decomposition proof, p. 2. Only the Noetherian statement proved there is used. The [arXiv listing](https://arxiv.org/abs/1402.1100) records acceptance for *Proceedings of the American Mathematical Society* in the comments to the 8 October 2014 version (listing read 19 December 2026).
- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://doi.org/10.1090/proc/12661), *Proceedings of the American Mathematical Society* 144 (2016), 917–924 (not read; unverified).
