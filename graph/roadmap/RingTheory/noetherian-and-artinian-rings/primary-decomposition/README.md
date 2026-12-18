# Primary decomposition of ideals

A primary decomposition expresses an ideal as an intersection (Altman–Kleiman, (18.13): finitely many primary ideals). Minimality does not make all
the components unique: the first uniqueness theorem recovers their radicals, while the second
recovers the components belonging to minimal primes.

For example, over a field $k$, Altman–Kleiman give the following family in $k[x,y]$
(Example 18.14):

$$
(x^2,xy)=(x)\cap(x^2,xy,y^n)\qquad(n\geq 1).
$$

The component $(x)$ stays fixed. The other component changes with $n$, but its radical
is always $(x,y)$.

## Primary ideals and colons

- [Primary ideals and their specified radicals](primary-ideal.md)
- [The least prime containing a primary ideal](least-prime.md)
- [Primary ideals over a principal prime](primary-ideals-over-a-principal-prime.md)
- [Finite intersections with a common primary radical](intersection.md)
- [The colon of an ideal by an element](colon-by-an-element.md)
- [Colons of a primary ideal](colon-of-primary.md)

## Existence via irreducible ideals

- [Irreducible ideals under intersection](irreducible-ideal.md)
- [Decomposition into irreducible ideals in a Noetherian ring](irreducible-decomposition.md)
- [Standard polarization of an irreducible monomial decomposition](standard-polarization-of-monomial-components.md)
- [Irreducible ideals in a Noetherian ring are primary](irreducible-implies-primary.md)
- [Lasker–Noether theorem: primary decomposition in a Noetherian module](../lasker-noether-theorem.md)

## Uniqueness and localization

- [Minimal primary decompositions of ideals](minimal-decomposition.md)
- [First uniqueness theorem for primary decomposition](first-uniqueness.md)
- [Localizing a primary ideal](localizing-a-primary-ideal.md)
- [Second uniqueness theorem for isolated primary components](second-uniqueness.md)

## Laurent binomial ideals

- [Primary decomposition of Laurent binomial ideals by partial characters](primary-decomposition-of-laurent-binomial-ideals/README.md)

## Associated primes of the quotient

For a Noetherian ring $A$, the component radicals in a minimal decomposition of $I$ are the
associated primes of the module $A/I$ (Altman–Kleiman, Theorem 18.20). Here an associated
prime of a module is the annihilator of an element of that module (Stacks, Tag 00LA: the annihilator must itself be prime).

- [Associated primes of modules](../associated-primes-of-modules/README.md)
- [Minimal primes over the annihilator of a finitely generated module over a Noetherian ring are associated primes](../associated-primes-of-modules/minimal-primes-associated.md)
- [Odd cycles and embedded primes](odd-cycles-and-embedded-primes/README.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, Definition 17.1, p. 101 (associated primes); (18.13) and Example 18.14, pp. 107–108 (decompositions and the polynomial example); Theorems 18.20 and 18.25, pp. 109–110 (uniqueness over a Noetherian ring, with a finitely generated ambient module in 18.25).
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, [Tag 00LA](https://stacks.math.columbia.edu/tag/00LA), Definition 10.63.1.
