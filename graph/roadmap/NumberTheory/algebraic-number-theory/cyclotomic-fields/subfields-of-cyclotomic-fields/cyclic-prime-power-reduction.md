# From cyclic prime-power subextensions to an abelian extension

Let $p$ be prime and let $E/\mathbb Q_p$ be a finite Galois extension with abelian Galois
group. Fix an algebraic closure of $\mathbb Q_p$ and, for each integer $m\ge 1$, a primitive
$m$-th root of unity $\zeta_m$ in it.

Suppose that for every intermediate field $F$ such that $F/\mathbb Q_p$ is Galois with
cyclic group of order $\ell^r$, for a prime $\ell$ and an integer $r\ge 1$, there is a
$\mathbb Q_p$-embedding of $F$ into $\mathbb Q_p(\zeta_{m_F})$ for some $m_F\ge 1$.
The level $m_F$ may depend on $F$.

Then $E$ admits a $\mathbb Q_p$-embedding into $\mathbb Q_p(\zeta_m)$ for some $m\ge 1$.
When $E=\mathbb Q_p$ there are no subextensions to test and $m=1$ suffices.

## Depends on

- [Prime numbers](../../../primes-primality/prime-number.md)
- [The field of $p$-adic numbers](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Abelian Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/abelian-galois-extensions/commutativity-of-the-automorphisms-of-a-galois-e.md)
- [Cyclic groups](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Algebraic closures](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [The primitive root condition](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/primitive-roots-of-unity/the-primitive-root-condition.md)
- [Subfield generated over a base field](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)

## Proof depends on

- [Structure of finite abelian groups](../../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md)
- [Chinese remainder theorem](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md), for splitting each cyclic factor into prime-power factors
- [Normal subgroups and Galois fixed fields](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/normal-subgroups-and-galois-fixed-fields.md), for the fields fixed by the kernels of the projections
- [The order-reversing Galois correspondence](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)
- [Galois automorphisms of a compositum](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/galois-automorphisms-of-a-compositum.md)
- [Normal field extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/normal-field-extension.md), for comparing the images of the subextensions in one closure
- [Primitive roots of unity in an algebraic closure](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/roots-of-unity-in-separably-closed-fields/algebraic-closure.md), for taking a common multiple of the levels

## Sources

- A. V. Sutherland, [*Number Theory I*, Lecture 20][sutherland2021kroneckerweber],
  MIT 18.785 (Fall 2021), reduction at the end of §20.1, p. 2 (not read; unverified).

[sutherland2021kroneckerweber]: https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf
