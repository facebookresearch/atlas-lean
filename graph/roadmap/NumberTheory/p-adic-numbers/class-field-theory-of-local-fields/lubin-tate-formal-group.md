# The Lubin–Tate formal group and its scalar action

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, with ring of integers $A$,
uniformizer $\pi$ and residue field of size $q$. Let $f\in A[[T]]$ satisfy
$f(T)\equiv\pi T\pmod{T^2}$ and $f(T)\equiv T^q\pmod{\pi}$.

There is a unique one-dimensional commutative formal group law $F_f$ over $A$ for which $f$ is an
endomorphism:

$$
f(F_f(X,Y))=F_f(f(X),f(Y)).
$$

For each $a\in A$ there is a unique endomorphism $[a]_f$ of $F_f$ with
$[a]_f(T)\equiv aT\pmod{T^2}$ and $[a]_f\circ f=f\circ[a]_f$. The assignment
$a\mapsto [a]_f$ embeds $A$ as a unital subring of the endomorphism ring, with

$$
[a+b]_f=F_f([a]_f,[b]_f),\qquad [ab]_f=[a]_f\circ[b]_f,\qquad [1]_f(T)=T,\qquad [\pi]_f=f.
$$

## Depends on

- [One-dimensional formal group laws](../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/formal-group-law.md)
- [Commutativity of a formal group law](../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md)
- [Homomorphism of formal group laws](../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/homomorphisms-and-isomorphisms-of-formal-group-l/law-hom.md), with the same source and target for an endomorphism
- [Uniformizers for a discrete valuation](../../../RingTheory/valuation-rings/discrete-valuation-rings/uniformizer.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Proof depends on

- [Lifting a linear form between Lubin–Tate series](lubin-tate-lifting.md), for the group law, the scalar series and their identities

## Sources

- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), Definitions 3.1–3.2, Proposition 3.5, Corollary 3.7(i) and Example 3.8, with $L=K$.
  The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse* 17(2)
  (arXiv:math/0606108v2, listing read 2026-12-19).
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  Propositions I.2.12 and I.2.14–15, Corollary I.2.17, Remark I.2.19(a)–(b) and Summary I.2.20.
