# Finite intersections with a common primary radical in a commutative semiring

Let `P` be
an ideal of a commutative semiring `A`. For any nonempty finite family `(Q i)` of ideals of `A`,
indexed by `i ∈ E`, each primary with radical `P`, the ideal `⋂ i ∈ E, Q i` (the infimum
`E.inf Q`) is primary and its radical is `P`.

The sources state this for commutative rings with identity; the case of commutative semirings is
derived here, from Mathlib's `Ideal.isPrimary_finsetInf` and `Ideal.radical_finset_inf`.

## Sources

- [J. S. Milne, *A Primer of Commutative Algebra* (Proposition 19.6, p. 90)](<https://www.jmilne.org/math/xnotes/CA.pdf>); [D. Abramovich, *Primary decompositions* (slide 5)](<https://www.math.brown.edu/dabramov/MA/s1617/252/MA252Ch4.pdf>).
