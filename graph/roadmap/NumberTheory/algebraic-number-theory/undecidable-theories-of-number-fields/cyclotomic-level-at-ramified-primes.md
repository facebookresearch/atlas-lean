# A cyclotomic level supported on the ramified primes

Let $K/\mathbb Q$ be a finite Galois extension with abelian Galois group, inside a fixed algebraic closure of $\mathbb Q$. Let $R$ consist of the rational primes $p$ for which some prime of $K$ over $p$ has ramification index greater than one.

There is an integer $m\ge 1$ such that $K\subseteq\mathbb Q(\zeta_m)$ and every prime divisor of $m$ belongs to $R$, where $\zeta_m$ is a primitive $m$-th root of unity.

## Depends on

- [Number fields and their rings of integers](../number-fields-embeddings/ring-of-integers.md)
- [Galois groups and the finite Galois criterion](../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Ramification index and residue degree in a tower](local-degree-boundedness.md)
- [Rational cyclotomic fields and their Galois groups](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/galois-group-of-rational-cyclotomic-field.md)

## Expansion

The [Kronecker-Weber theorem](../cyclotomic-fields/subfields-of-cyclotomic-fields/kronecker-weber-theorem.md) gives containment without the restriction on $m$. Separate the local cyclotomic containment at each $p\in R$, the inertia bound after adjoining the corresponding roots of $p$-power order, and generation of the global Galois group by inertia at ramified primes (Milne, Lemma I.4.17).

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter I, Theorem 4.16 and Lemma 4.17, pp. 49–50. The restriction on the prime divisors of the level comes from the choice of $L$ in the proof of Theorem 4.16 on p. 50.
