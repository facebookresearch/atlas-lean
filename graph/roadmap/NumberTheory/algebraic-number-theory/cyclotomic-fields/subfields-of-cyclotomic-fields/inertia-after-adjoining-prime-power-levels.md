# Inertia after adjoining the ramified prime-power levels

Let $K/\mathbb Q$ be a finite abelian Galois extension and let $S$ be the finite set of
rational primes that ramify in $K$. For a positive integer $d$, write $\zeta_d$ for a
primitive $d$-th root of unity in an algebraic closure of the field in question.
Suppose that for each $p \in S$ we are given a prime $\mathfrak p$ of $K$ above $p$ and
a positive integer $m_p$ such that the completion $K_{\mathfrak p}$ embeds over $\mathbb Q_p$
into $\mathbb Q_p(\zeta_{m_p})$. Let $n_p$ be the largest nonnegative integer for which
$p^{n_p}$ divides $m_p$, and put

$$
m=\prod_{p\in S}p^{n_p}, \qquad L=K(\zeta_m).
$$

For every $p\in S$ and every prime $\mathfrak q$ of $L$ above $p$, the inertia group
$I_{\mathfrak q}$ in $\operatorname{Gal}(L/\mathbb Q)$, consisting of automorphisms acting
trivially on the residue field $\mathcal O_L/\mathfrak q$ of the ring of integers $\mathcal O_L$,
satisfies

$$
I_{\mathfrak q} \cong (\mathbb Z/p^{n_p}\mathbb Z)^\times.
$$

If $S$ is empty, $m=1$ and there are no primes in the assertion.

## Depends on

- [Abelian Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/abelian-galois-extensions/commutativity-of-the-automorphisms-of-a-galois-e.md)
- [The ring of integers of a number field](../../number-fields-embeddings/ring-of-integers.md)
- [Finiteness of the set of ramified primes](../../discriminants-ramification/ramification-in-extensions-of-number-fields/finite-ramified-primes.md)
- [The field of $p$-adic numbers](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [The maximal power dividing a natural number](../../../p-adic-numbers/p-adic-valuations-norms-and-completion/the-p-adic-valuation-on-natural-numbers/the-maximal-power-dividing-a-natural-number.md)
- [The primitive root condition](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/primitive-roots-of-unity/the-primitive-root-condition.md)
- [Subfield generated over a base field](../../../../FieldTheory/extensions-and-closure/generated-subfield.md)
- [The completion at a chosen prime](completion-of-a-compositum.md)
- [The inertia subgroup and its local description](decomposition-and-inertia-under-completion.md)

## Proof depends on

- [The Galois group of a cyclotomic field over $\mathbb Q$](../galois-group-of-a-cyclotomic-field.md)
- [Galois automorphisms of a compositum](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/galois-automorphisms-of-a-compositum.md)
- [The totally ramified prime-power level](local-cyclotomic-prime-power-level.md)
- [The unramified prime-to-$p$ level](local-cyclotomic-prime-to-p-level.md)
- [Inertia in an intermediate field containing the totally ramified factor](inertia-over-the-unramified-factor.md)

## Informally uses

- [Local Kronecker–Weber theorem](local-abelian-cyclotomic-embedding.md), to supply the embeddings when applying this result. The assertion assumes them.

## Expansion

For a fixed $p$, compare the chosen completion of $K$ with the one below $\mathfrak q$.
Use a common prime-to-$p$ multiple of $m_p/p^{n_p}$ and $m/p^{n_p}$ to bound the completed
compositum from above. Identify inertia by restriction to the $p$-power factor.

## Sources

Derived here with the [original conventions and credits](README.md#inertia-and-local-levels).
