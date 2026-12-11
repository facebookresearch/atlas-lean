# Calculating colon ideals

For a submodule $N$ and a set $S$ of elements, $(N:S)$ is an ideal of *scalars*. It is not the quotient module $M/N$. For the starting notation see [Colon of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-ideal.md) and [The colon of an ideal by an element](https://github.com/facebookresearch/atlas-lean/blob/b4c3ddfa93ecb75a57a30911acaafd85b244555b/graph/roadmap/RingTheory/noetherian-and-artinian-rings/primary-decomposition/colon-by-an-element.md). The laws here explain which tests can be combined, and what a colon tells us about the ideal we started with.

## Containment and generators

- [How the colon changes under inclusion](changing-the-two-arguments.md)
- [The colon is the whole semiring exactly when the tested set is contained in the submodule](unit-ideal-test.md)
- [A two-sided ideal is contained in each of its colons](two-sided-ideal-lower-bound.md)
- [Testing a generating set suffices for the colon of a submodule](testing-a-generating-set.md)
- [Colons turn intersections of targets and unions of test sets into intersections](intersections-and-unions.md)

## Calculations and applications

- [Prime exponents in the quotient of two nonzero ideals of a principal ideal domain](prime-exponents-in-a-pid.md)
- [Lifting finite generation from a colon and an enlarged ideal](../../noetherian-and-artinian-rings/finite-generation-from-a-colon.md)
- [Lifting principality from a colon and an enlarged ideal](../../factorization-domains/principality-from-a-colon.md)
- [The short exact sequence from multiplication by a ring element](exact-sequence-from-a-colon.md)

Over the integers this gives $((m):(n))=(m/\gcd(m,n))$ for positive $m,n$ (Lynn, *Ideal Quotients*, integer example). For the different factorization statement when a principal ideal contains the numerator ideal, see [An ideal inside a principal ideal is that ideal times a colon](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-by-principal-ideal.md). For the behavior of the radical when the numerator ideal is primary, see [Colons of a primary ideal](https://github.com/facebookresearch/atlas-lean/blob/b4c3ddfa93ecb75a57a30911acaafd85b244555b/graph/roadmap/RingTheory/noetherian-and-artinian-rings/primary-decomposition/colon-of-primary.md).

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern course notes, 2013/14, Construction 1.1(d), p. 9; Example 1.4(d), p. 10; Definition 3.12(b) and Example 3.13(a), p. 29.
- Ben Lynn, [*Commutative Algebra: Ideal Quotients*](https://crypto.stanford.edu/pbc/notes/commalg/idealquotient.html), revision of 30 January 2026 (server Last-Modified), integer example and the numbered identities following it.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 05K7](https://stacks.math.columbia.edu/tag/05K7), Algebra §10.28, Definition 10.28.2 and Examples 10.28.4, 10.28.5 and 10.28.7.
