# Dividing the KRS images gives a Gröbner basis

Let $m$ and $n$ be positive integers, $K$ a [field](../../../../Algebra/rings-and-fields/field.md), $X$ an $m\times n$ matrix of indeterminates, and $K[X]$ the polynomial ring in its entries. Fix a [monomial order](../../gr-bner-bases/monomial-order.md) on $K[X]$ in which the initial monomial of each minor is the product of its main-diagonal entries. Let $I$ be an [ideal](../../../commutative-rings/ideal.md) of $K[X]$ with a $K$-[basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) $B$ of standard bitableaux, and let $S\subseteq I$. Assume that for every $\Sigma\in B$ there is $s\in S$ with $\mathrm{in}(s)\mid\mathrm{KRS}(\Sigma)$, where $\mathrm{KRS}$ is the [KRS map](krs-bijection.md). Then $S$ is a [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md) of $I$ and $\mathrm{in}(I)=\mathrm{KRS}(I)$, where $\mathrm{in}(I)$ is the [initial ideal](../initial-ideal.md) and $\mathrm{KRS}(I)$ is the $K$-vector space spanned by the monomials $\mathrm{KRS}(\Sigma)$ for $\Sigma\in B$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Monomial order](../../gr-bner-bases/monomial-order.md)
- [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md)
- [Initial ideal for a monomial order](../initial-ideal.md)
- [The KRS map is a bijection between standard bitableaux and monomials](krs-bijection.md)

## Proof depends on

- [The KRS map is a bijection between standard bitableaux and monomials](krs-bijection.md)
- [Gröbner basis](../../gr-bner-bases/is-groebner-basis.md)
- [Initial ideal for a monomial order](../initial-ideal.md)

## Expansion

- Define bitableaux, standard bitableaux and the map $\mathrm{KRS}$ (Bruns–Conca, §§1 and 4).

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §5, Lemma 5.2(a). Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
