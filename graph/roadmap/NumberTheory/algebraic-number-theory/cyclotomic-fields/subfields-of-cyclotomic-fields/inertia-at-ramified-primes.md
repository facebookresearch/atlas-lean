# Inertia above ramified primes after adjoining roots of unity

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

## Proof depends on

- [The Galois group of a cyclotomic field over $\mathbb Q$](../galois-group-of-a-cyclotomic-field.md)
- [Galois automorphisms of a compositum](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/galois-automorphisms-of-a-compositum.md)
- [Maximal unramified subextension](../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md)
- [A totally ramified and an unramified extension meet in the base](../../discriminants-ramification/maximal-unramified-subextension/inf-eq-bot-of-ramification-idx-eq-finran.md)

## Expansion

Link the description of inertia over the maximal unramified subfield of a completion,
the completion of the compositum, and the ramification and Galois groups of local
cyclotomic extensions of $p$-power and prime-to-$p$ levels.

## Sources

- A. V. Sutherland, [*Number Theory I*, Lecture 20](https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf),
  MIT 18.785 (Fall 2021), proof of Proposition 20.3, pp. 1–2, through the displayed
  isomorphisms for $I_p$ on p. 2.
- A. V. Sutherland, [*Number Theory I*, Lecture 7](https://math.mit.edu/classes/18.785/2021fa/LectureNotes7.pdf),
  MIT 18.785 (Fall 2021), Definition 7.10, p. 4 (inertia group).
