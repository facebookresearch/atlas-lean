# The support ideal of a multiplicative valuation

Let $R$ be a commutative ring with identity and let $M$ be a linearly ordered commutative monoid with least, absorbing element $0$ and strictly order-preserving multiplication by each positive element. For a multiplicative valuation $v:R\to M$, its **support** is the ideal

$$
 \operatorname{supp}(v)=\{r\in R:v(r)=0\}.
$$

Here $0$ on the right is the absorbing value, not the multiplicative identity. The definition does not require $M$ to be nontrivial.

## Sources

- Torsten Wedhorn, [*Adic Spaces*](https://arxiv.org/pdf/1910.05934v1), arXiv:1910.05934v1 (October 2019), Definition 1.22 and Remark 1.25, p. 7, for the vanishing set as an ideal in the group-valued case.
- Peter Scholze and Jared Weinstein, [*Berkeley Lectures on p-adic Geometry*](https://people.mpim-bonn.mpg.de/scholze/Berkeley.pdf), Annals of Mathematics Studies 207, author PDF of 27 March 2020, Definition 2.3.1 and the following kernel observation, p. 13, for continuous valuations. The stated result uses a value monoid, not necessarily a group with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Valuation.supp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Basic.lean#L1025 "Valuation.supp").
