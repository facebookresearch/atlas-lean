# The local cyclotomic extension of prime-power level

Let $p$ be a prime and $a\ge 0$ an integer. For a primitive $p^a$-th root of unity
$\zeta_{p^a}$ in an algebraic closure of $\mathbb Q_p$, put $T=\mathbb Q_p(\zeta_{p^a})$.
Then $T/\mathbb Q_p$ is Galois and totally ramified: its residue degree is one and its
ramification index equals its degree. The exponent of the action on the root gives an
isomorphism

$$
\operatorname{Gal}(T/\mathbb Q_p)\longrightarrow (\mathbb Z/p^a\mathbb Z)^\times,
\qquad \sigma\longmapsto u\quad\text{where }\sigma(\zeta_{p^a})=\zeta_{p^a}^{u}.
$$

For $a\ge 1$ the degree is $p^{a-1}(p-1)$, including degree one for $p=2$, $a=1$.
For $a=0$ the field is $\mathbb Q_p$ and the unit group modulo one is trivial.

## Depends on

- [The field of $p$-adic numbers](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Primitive roots of unity](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/primitive-roots-of-unity/the-primitive-root-condition.md)
- [Subfield generated over a base field](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [Finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)
- [Ramification index and residue degree](../../../../RingTheory/ramification/totally-ramified-extensions-and-eisenstein-polyn/finrank-eq-ramification-idx-mul-finrank.md)

## Proof depends on

- [Eisenstein's criterion](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/eisenstein-criterion.md)
- [Total ramification at a global Eisenstein prime](../../discriminants-ramification/total-ramification-of-eisenstein-generat.md)
- [Completion of a cyclotomic compositum](completion-of-a-compositum.md)
- [Preservation of ramification index under completion](../../discriminants-ramification/completions-of-number-fields-at-finite-places/ramification-index-under-finite-place-completion/ramification-idx-adic-completion-integer.md)
- [Decomposition and inertia under completion](decomposition-and-inertia-under-completion.md)
- [The Galois group of a cyclotomic field over $\mathbb Q$](../galois-group-of-a-cyclotomic-field.md)

## Expansion

For positive $a$, determine the shifted cyclotomic polynomial modulo $p$ and its constant
term over the integers. Pass from the unique prime over $p$ to its completion and track
the exponent action.

## Sources

Derived here with the [cyclotomic conventions](README.md#inertia-and-local-levels).
