# Cyclotomic character and Tate twists

For a field `k`, the absolute Galois group
has a unique continuous character into the product of the prime-to-characteristic
p-adic unit groups, determined by its action on all roots of unity. Its components
are Mathlib's cyclotomic characters restricted to the absolute Galois group.
For a finite discrete abelian Galois module of order prime to the characteristic,
the `i`-th twist keeps its underlying group and multiplies the original action of
`σ` by $\chi(\sigma)^i$. The construction extends to filtered discrete colimits and
cofiltered limits.

The scalar integral and torsion models have the specified reduction and multiplication
transition maps. The geometric integral model uses power maps and the geometric torsion
model uses inclusions. Compatible primitive roots give equivariant finite-level and
limit identifications; changing the compatible roots changes the identifications by a
p-adic unit. Positive finite twists identify with tensor powers of roots of unity.
Rational twists are tensor twists, the twisted dual uses `Representation.dual`, and the
rational geometric Tate module is one-dimensional with cyclotomic action. Over a number
field, the character and scalar twists descend to the maximal extension unramified
outside a set containing the infinite places and the places above the chosen prime.

Conventions: the algebraic closure presents the absolute Galois group, which is unchanged
by restricting to the separable closure. `PrimeToChar` allows every positive order in
characteristic zero. `QZ` is the quotient by the image of the p-adic integers
(`PadicInt.subring`). `unramifiedExtension` is the fixed field of the subgroup generated
by all inertia groups outside the prescribed set of places. All geometric identifications
are chosen, including the rational one; no canonical scalar-to-geometric identification
is asserted.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition, electronic edition version 2.3 (2020), Definition (7.3.6), the subsequent remarks on p. 398, and Proposition (8.3.4); J. Bellaïche, *An introduction to the conjecture of Bloch and Kato* (2009), §§2.1.2–2.1.3.
