# Intersection of a Euclidean domain with its proper reciprocal ring

Let $D$ be a commutative integral domain with fraction field $K$ and an integer-valued Euclidean function $f$ on nonzero elements, monotone under multiplication by nonzero elements. Let $R(D)$ be the unital subring of $K$ formed from the reciprocals of all nonzero elements of $D$.

For any nonzero nonunit $u\in D$ and $n\ge0$ one has $f(u^n)\ge f(1)+n$. If even one such $u$ belongs to $R(D)$, then $R(D)=K$. Thus when $R(D)\ne K$,

$$
D\cap R(D)=D^\times\cup\{0\},
$$

and this intersection is a subfield of $K$.

## Depends on

- [A natural-number Euclidean function on an integral domain](../euclidean-division.md): subtract the value at one for the integer-valued convention.
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)

## Proof depends on

- [Euclidean comparison for the ring of unit fractions](euclidean-comparison-for-unit-fractions.md)

## Expansion

Check the source for the properness assumption. Divide a nonzero element by its product with a nonunit to obtain strict growth. Then compare arbitrary numerators with powers of that nonunit.

## Sources

- Neil Epstein, *The unit fractions from a Euclidean domain generate a DVR*, DOI 10.1007/s11587-024-00922-0, for the reciprocal-ring setting.
