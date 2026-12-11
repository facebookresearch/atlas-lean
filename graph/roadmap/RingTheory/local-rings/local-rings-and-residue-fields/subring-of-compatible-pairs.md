# The pullback subring of two ring homomorphisms

Let $R$ and $S$ be rings with identity, let $T$ be a semiring with identity, and let $f:R\to T$ and $g:S\to T$ preserve addition, multiplication, zero and one. Their pullback subring of $R\times S$ consists of precisely the pairs $(r,s)$ with $f(r)=g(s)$, with the operations inherited from the product. Commutativity of multiplication is not assumed for $R$, $S$ or $T$, and neither map has to be onto.

## Related results

- [Milnor squares of ideals with zero intersection](../../ideals-and-constructions/injective-quotient-mk-prod-and-exists-of.md)

## Sources

- M. Chhiti, M. Jarrar, S. Kabbaj and N. Mahdou, [*Prüfer conditions in an amalgamated duplication of a ring along an ideal*](https://arxiv.org/pdf/1601.07656v1), arXiv:1601.07656v1, §1, p. 1, for the self-pullback of a quotient of a commutative ring, not the general noncommutative statement.
- The Stacks Project, *More on Algebra*, [Situation (Tag 08KH)](https://stacks.math.columbia.edu/tag/08KH), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for a pullback of commutative rings with one surjective map; the declaration does not assume surjectivity and permits a semiring as common target.
- Mathlib: [RingHom.pullback](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Pullback.lean#L52 "RingHom.pullback").
