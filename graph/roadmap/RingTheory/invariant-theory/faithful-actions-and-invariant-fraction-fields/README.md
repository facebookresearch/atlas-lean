# Faithful actions on rings and their fraction fields

Let $A$ be a commutative unital semiring, $B$ a unital $A$-algebra (not necessarily commutative), and $G$ a group acting on $B$ by unital semiring automorphisms. Write $i:A\to B$ for the structure map. We say the action is **faithful with fixed base $A$** if:

1. Two group elements inducing the same map $B\to B$ are equal.
2. Each $g\in G$ commutes with scalar multiplication: $g(a\cdot b)=a\cdot g(b)$ for $a\in A$, $b\in B$.
3. For every $b\in B$ fixed by all of $G$, there exists $a\in A$ with $i(a)=b$.

The fixed elements thus form the *image* of the base map. The condition does not by itself require that $i$ be injective, or that $G$ be finite.

## Idea

A faithful action and equality of the fixed subring with the image of the base are separate conditions. For domains $A\subseteq B$ with compatible actions, integrality of $B$ over $A$ lets one pass from a faithful action with $B^G=A$ to the same property on fraction fields. If the group is finite, this passage does not need a separate integrality hypothesis. In the other direction, integrality and an integrally closed base let one recover the fixed ring from the fixed field.

Related reading: [The fixed subring of a group action](../invariants-of-finite-groups/fixed-subring.md), [A ring is integral over the fixed subring of a finite group](../invariants-of-finite-groups/integral-over-invariants.md), [Fixed elements commute with localization](../../not-yet-classified/invariant-localization/is-localization-of-mem-range-iff.md).

## Statements

- [Faithful action with the prescribed fixed base](fixed-base-action.md)
- [Identifying a faithfully acting scalar semiring with the fixed elements](fixed-subsemiring-isomorphism.md)
- [Passing the fixed-base condition to a quotient of the scalars](surjective-base-change.md)
- [A finite faithful action on a domain gives all automorphisms over the fixed base](all-algebra-automorphisms.md)
- [Passing a faithful action to fraction fields using integrality](integral-ascent.md)
- [The fixed field of fractions for a finite faithful action](finite-ascent.md)
- [Recovering the fixed ring from an integral extension and its fraction fields](integrally-closed-descent.md)
- [A fraction-field criterion for a finite faithful action with prescribed fixed ring](fraction-field-criterion.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Corollary 3.11, p. 38.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 03B7](https://stacks.math.columbia.edu/tag/03B7), the example of the simultaneous sign change on a polynomial ring in infinitely many variables: the fraction field of its invariant ring is the invariant field. This is an example, not the general assertion.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 09EA](https://stacks.math.columbia.edu/tag/09EA), proof of the lemma, for recovery of the fixed ring when the base is a discrete valuation ring and the upper ring is its integral closure in a finite Galois extension.
