# Colons of a primary ideal

Let $Q$ be a $P$-primary ideal of a commutative ring $A$ with identity. The effect of taking
$(Q:x)$ depends on where $x\in A$ lies:

- For $x\in Q$, the colon is $A$.
- For $x\notin Q$, the colon remains $P$-primary: it is primary and has radical $P$.
- For $x\notin P$, one has the stronger equality $(Q:x)=Q$.

## Expansion

Statement prerequisites:

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Prime two-sided ideal](../../../Algebra/associative-algebras/jacobson-s-commutativity-theorem/is-prime-ideal.md)
- [Radical of an ideal](../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Primary ideals and their specified radicals](primary-ideal.md)
- [The colon of an ideal by an element](colon-by-an-element.md)

## Remarks

For a primary submodule $N$ of a module $M$ over a commutative semiring with identity,
[Submodule.IsPrimary.radical_colon_singleton_eq_ite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsPrimary.lean#L104 "Submodule.IsPrimary.radical_colon_singleton_eq_ite") identifies the radical of
$(N:x)$, given a decision whether $x\in N$: it is the whole ring for $x\in N$, and otherwise
the radical of the ideal of scalars carrying all of $M$ into $N$. This is a statement about
the radical, not about primaryness of the colon or equality of the colon with $N$.

## Sources

- Dan Abramovich, [*Primary decompositions*](https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch4.pdf), MA 252 notes dated February 11, 2017, slide 6, lemma on colon ideals.
