# Dividing a Noetherian local ring by the first i members of a system of parameters

Let $(R, \mathfrak m)$ be a commutative Noetherian local ring of Krull dimension $d$, and let $x_1, \dots, x_d \in \mathfrak m$ generate an ideal of definition of $R$, that is, an ideal $I$ with $\sqrt I = \mathfrak m$. Then for every $i = 1, \dots, d$,

$$
\dim R/(x_1, \dots, x_i) = d - i .
$$

## Depends on

- [Krull dimension of a commutative semiring](krull-dimension.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Radical of an ideal](../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Proof depends on

- [Dividing a Noetherian local ring by one element lowers its dimension by at most one](dimension-of-quotient-by-one-element.md)
- [Dimension theorem for Noetherian local rings](../graduate-commutative-algebra/filtrations-and-hilbert-functions/dimension-theorem.md)

## Remarks

- A sequence $x_1, \dots, x_d$ as in the statement is a [system of parameters](../graduate-commutative-algebra/filtrations-and-hilbert-functions/system-of-parameters.md) of $R$.
- Altman and Kleiman state the analogous result for a system of parameters of a finitely generated module over a Noetherian local ring as Exercise (21.6).

## Sources

- The Stacks Project, version 58aa526 (9 December 2026), Section 10.60 (Dimension), Lemma 10.60.14, <https://stacks.math.columbia.edu/tag/02IE>, and Section 10.59 (Noetherian local rings), Definition 10.59.1, <https://stacks.math.columbia.edu/tag/07DU>, for ideals of definition.
