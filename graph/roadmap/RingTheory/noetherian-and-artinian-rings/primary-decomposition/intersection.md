# Finite intersections with a common primary radical

Fix a [prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md) $P$ of a
commutative ring $A$ with identity. For any nonempty finite family $(Q_i)_{i\in E}$ of
[$P$-primary ideals](primary-ideal.md) of $A$, the [ideal](../../commutative-rings/ideal.md)
$\bigcap_{i\in E}Q_i$ is primary and its
[radical](../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md) is $P$.

## Remarks

For ideals of a commutative semiring with identity,
[Ideal.isPrimary_finsetInf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/IsPrimary.lean#L67 "Ideal.isPrimary_finsetInf") gives primaryness of a nonempty finite intersection
if all the ideals are primary with a common radical. Under the common-radical hypothesis alone,
[Ideal.radical_finset_inf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L903 "Ideal.radical_finset_inf") identifies the radical of the intersection with that
of any member.

## Sources

- Dan Abramovich, [*Primary decompositions*](https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch4.pdf), MA 252 notes dated February 11, 2017, slide 5, intersection lemma.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03, Proposition 19.6, p. 90.
