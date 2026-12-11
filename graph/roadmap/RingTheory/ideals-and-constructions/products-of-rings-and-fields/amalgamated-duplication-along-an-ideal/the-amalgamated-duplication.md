# Amalgamated duplication of a ring along an ideal

Let $R$ be a commutative ring with identity and $I$ an ideal. The **amalgamated duplication** $R\bowtie I$ is the subring of $R\times R$ consisting of pairs $(x,y)$ such that $y-x\in I$. In pullback notation this is $R\times_{R/I}R$, with both maps to $R/I$ the same quotient map. Its $R$-algebra structure uses the diagonal map $r\mapsto(r,r)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/quotient-ring.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [The pullback subring of two ring homomorphisms](../../../local-rings/local-rings-and-residue-fields/subring-of-compatible-pairs.md)

## Remarks

This named construction uses the general subring `RingHom.pullback` with the quotient map in both positions.

## Related results

- [Milnor squares of ideals with zero intersection](../../injective-quotient-mk-prod-and-exists-of.md)

## Sources

- H. R. Maimani and S. Yassemi, [*Zero-divisor graphs of amalgamated duplication of a ring along an ideal*](https://arxiv.org/pdf/math/0701631v1), arXiv:math/0701631v1, §2, p. 2, for the definition by the difference of the coordinates.
- M. Chhiti, M. Jarrar, S. Kabbaj and N. Mahdou, [*Prüfer conditions in an amalgamated duplication of a ring along an ideal*](https://arxiv.org/pdf/1601.07656v1), arXiv:1601.07656v1, §1, p. 1, for the identical pair of quotient maps.
- M. D’Anna and M. Fontana, [*An amalgamated duplication of a ring along an ideal: the basic properties*](https://arxiv.org/pdf/math/0605602v1), arXiv:math/0605602v1, Lemma 2.4(a), p. 4, for the diagonal embedding.
