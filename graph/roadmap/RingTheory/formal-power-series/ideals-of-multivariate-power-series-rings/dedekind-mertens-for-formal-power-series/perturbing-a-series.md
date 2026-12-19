# A small change to a series preserves the content comparison

Let $(R,\mathfrak m)$ be a commutative Noetherian local ring. Choose $f,g\in R[[X]]$, $i\geq0$, a unit $u\in R[[X]]$ and $b\in\mathfrak m c(g)$. Set $h=g+bX^iu$. Then $c(h)=c(g)$. Furthermore, for every ideal $J$ of $R$,

$$Jc(f)c(h)=Jc(fh)\quad\Longrightarrow\quad Jc(f)c(g)=Jc(fg).$$

The implication transfers the comparison for the modified series back to the original one.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [The coefficient content of a formal power series](coefficient-content.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md), in the multiplicative monoid of the series ring.
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [Content estimates for the sum and product of two series](sum-and-product-estimates.md)
- [Multiplication by a series of unit content preserves content](content-preserved-by-a-unit-content-series.md)
- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md), applied to an ideal as an $R$-module.

## Expansion

Apply Nakayama first to the quotient formed from $c(g)$ and $c(h)$, then to the quotient of $Jc(f)c(g)$ by $Jc(fg)$. Both applications require finite generation; use Noetherianity and track the maximal-ideal multiple in each comparison.

## Sources

- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://arxiv.org/pdf/1402.1100v2), arXiv:1402.1100v2 (8 October 2014), §2, Lemma 2.4, pp. 3–4, including its second assertion for an arbitrary ideal $J$. The [arXiv listing](https://arxiv.org/abs/1402.1100) records acceptance for *Proceedings of the American Mathematical Society* in the comments to the 8 October 2014 version (listing read 19 December 2026).
- N. Epstein and J. Shapiro, [*A Dedekind–Mertens theorem for power series rings*](https://doi.org/10.1090/proc/12661), *Proceedings of the American Mathematical Society* 144 (2016), 917–924 (not read; unverified).
