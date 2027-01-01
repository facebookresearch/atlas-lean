# The Cassels–Tate pairing and the Poitou–Tate pairing

Let $K$, $A$, $A^\vee$, $m$, $S$, $G_S$, $A_m$ and $A^\vee_m$ be as in
[Local classes orthogonal to the Selmer group](local-classes-orthogonal-to-the-selmer-group.md), with $A^\vee_m$ identified
with $\operatorname{Hom}(A_m, \mu_m)$ by the Cartier duality pairing, and let $\text{Ш}_S(K, A)$ and
$\delta \colon \text{Ш}_S(K, A) \to \text{Ш}^2(G_S, A_m)$ be as in
[Elements of the Shafarevich–Tate group divisible by m over G_S](elements-divisible-by-m-over-g-s.md). Let
$(\,,)_{PT} \colon \text{Ш}^2(G_S, A_m) \times \text{Ш}^1(G_S, A^\vee_m) \to \mathbb{Q}/\mathbb{Z}$ be the perfect pairing of
[Poitou–Tate duality](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/poitou-tate-duality.md).
A class $b' \in \text{Ш}^1(G_S, A^\vee_m)$ maps to an element $a'$ of $\text{Ш}(K, A^\vee)[m]$, its image in
$H^1(G_S, A^\vee(K_S))$, which is locally trivial at $S$ and, by good reduction, outside $S$.

**Theorem.** There is a sign $\eta \in \{1, -1\}$ such that for all $a \in \text{Ш}_S(K, A)$ and $b' \in \text{Ш}^1(G_S, A^\vee_m)$,
with $a'$ the image of $b'$ and $\langle\,,\rangle$ the [Cassels–Tate pairing](../construction-of-the-cassels-tate-pairing/cassels-tate-pairing-of-an-abelian-variety.md),

$$\langle a, a'\rangle = \eta\,(\delta(a), b')_{PT}.$$

This is the commutativity, up to sign, of the right-hand square of the diagram in Milne's proof of Theorem I.6.13 (a),
whose third vertical arrow is the Poitou–Tate isomorphism $\text{Ш}^2_S(K, A_m) \to \text{Ш}^1_S(K, A^t_m)^*$.

## Depends on

- [The Cassels–Tate pairing of an abelian variety](../construction-of-the-cassels-tate-pairing/cassels-tate-pairing-of-an-abelian-variety.md)
- [Poitou–Tate duality](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/poitou-tate-duality.md)
- [Elements of the Shafarevich–Tate group divisible by m over G_S](elements-divisible-by-m-over-g-s.md), for $\delta$
- [Local classes orthogonal to the Selmer group](local-classes-orthogonal-to-the-selmer-group.md), for $S$ and the notation $G_S$, $A_m$, $A^\vee_m$
- [Places of good reduction](../selmer-and-shafarevich-tate-groups/places-of-good-reduction.md), for the local triviality of $a'$ outside $S$, applied to $A^\vee$
- [Dual abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/dual-abelian-scheme.md), for the good reduction of $A^\vee$ outside $S$

## Proof depends on

- [Local two-cocycles for the Poitou–Tate pairing](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/local-two-cocycles-for-the-poitou-tate-pairing.md): take $M=A^\vee_m$, identify $M^D$ with $A_m$, and use the classes $b'$ and $\delta(a)$ in that order.
- [The Weil pairing and the Cartier duality of A[m] and its dual](../construction-of-the-cassels-tate-pairing/weil-pairing-and-cartier-duality.md), for the sign (its item 1)
- [The Cassels–Tate pairing does not depend on the choices](../construction-of-the-cassels-tate-pairing/independence-of-the-choices-in-the-cassels-tate-pairing.md)

## Expansion

The following comparisons remain.

- For the local cocycles in the linked lemma, sum the local invariants over $S$. Prove independence of the choices and compare the sum with the pairing from the $S$-idèle class formation. Relate the local zero-cochain formula to the one using a local one-cochain trivializing the degree-two class, with the sign dictated by the cup differential.
- Represent $b'$ by a cocycle $\tau'$ locally a coboundary at $S$. Represent $\delta(a)$ by $d\sigma$, where $\sigma$ lifts a cocycle for $a$ through multiplication by $m$. Compare the local classes with those in the Cassels–Tate construction, including the places outside $S$. The class $a$ need not be killed by $m$; justify the passage from a construction using an integer killing both classes.
- Track the sign from the order of the factors and the comparison of the Weil and Cartier pairings, and show that the resulting sign works for all the classes in the statement.

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, Chapter I, [Theorem 4.10(a), pp. 56–57](https://www.jmilne.org/math/Books/ADTnot.pdf#page=64), for the perfect pairing, [the cochain description, pp. 64–65](https://www.jmilne.org/math/Books/ADTnot.pdf#page=72), and [the end of the proof of Theorem 6.13(a), p. 88](https://www.jmilne.org/math/Books/ADTnot.pdf#page=96), for the diagram and its third vertical map.
