# Local base change for tempered representations of GLₙ

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, with
$\mathrm{Gal}(E/F)=\langle\sigma\rangle$. Let $n\ge 1$. Write $\pi$ and $\Pi$ for irreducible
tempered representations of $\mathrm{GL}_n(F)$ and $\mathrm{GL}_n(E)$ respectively. Lifting is in the
sense of [Shintani's character identity](shintani-lifting-as-equality-on-regular-twisted-classes.md).

**Theorem.**

- (a) Every $\pi$ has a unique lift up to isomorphism, and this lift is tempered.
- (b) Every $\Pi\simeq\Pi\circ\sigma$ lifts at least one tempered $\pi$.
- (c) Changing the generator $\sigma$ does not change the lifting relation.
- (d) If $\Pi$ lifts $\pi$, their central characters satisfy
  $\omega_\Pi(z)=\omega_\pi(N_{E/F}z)$ for $z\in E^\times$, where $N_{E/F}$ is the field norm.
- (e) Suppose $E$ and $F$ are Galois over a common subfield $L$. If $\Pi$ lifts $\pi$, then for
  every $\tau\in\mathrm{Gal}(E/L)$, $\Pi\circ\tau$ lifts $\pi\circ(\tau|_F)$, with the field
  automorphisms acting on matrix entries.

## Expansion

The first three pages under Proof depends on give the uniqueness in (a), part (d) and the step from (c) to (e).
What is left is the existence in (a), and (b) and (c). For these, break down the reduction to discrete series and their twisted counterparts in §6.2 (including
Lemmas 6.3–6.4). In §6.3 isolate the globalization in Lemma 6.5, the use of the simple trace
identity (4.6) and the normalization by global Whittaker functionals in (6.4). The global input
on p. 54 is the Satake-power criterion, not the existence of global base change.

## Depends on

- [Shintani lifting as equality on regular twisted classes](shintani-lifting-as-equality-on-regular-twisted-classes.md)
- [Tempered and unitary representations of GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/tempered-and-unitary-representations-of-gl-n.md)

## Proof depends on

- [A representation of GLₙ over a local field has at most one lift](uniqueness-of-local-lifts.md), for the uniqueness in (a)
- [Central characters of local lifts](central-characters-of-local-lifts.md), for (d)
- [Local lifts and field automorphisms](local-lifts-and-field-automorphisms.md), which together with (c) gives (e)
- [Twisted characters of GLₙ are locally integrable functions](regularity-of-twisted-characters.md), for the comparison of characters
- [Hecke-algebra corners of smooth representations and independence of their characters](../../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/hecke-algebra-corners-and-character-independence.md), for the fixed-vector argument in Lemma 6.3
- [Essentially square-integrable representations of GLₙ](../../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/essentially-square-integrable-representations-of-gl-n.md), for the discrete series case
- [The fundamental lemma for spherical Hecke functions on GLₙ](spherical-fundamental-lemma.md), for matching the spherical test functions away from the selected places
- [Cuspidal twists from equality of Satake powers](cuspidal-twists.md), for separating the terms in (6.2) and (6.5)
- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](../whittaker-fourier-expansion.md), for the normalization in (6.4)

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Introduction, p. x; Chapter 1, §2.1, p. 10,
  (4.6), p. 44, §6.1, Theorem 6.2(a)–(e), p. 51, and §§6.2–6.3, pp. 51–57.
