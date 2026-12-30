# Reduction of a totally ramified extension to a quasi-finite residue field

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang whose residue field $k$ is algebraically closed, and $L/K$ a totally ramified finite Galois extension with group $G$. Then there are a quasi-finite field $k_0$ whose algebraic closure is $k$, a finite extension $K_1$ of $K_0 = W(k_0)[1/p]$ inside $K$, and a finite totally ramified Galois extension $L_1/K_1$ inside $L$ such that

1. $K/K_1$ is unramified, so that $L_1$ and $K$ are linearly disjoint over $K_1$, and
2. $L_1K = L$.

Then restriction to $L_1$ is an isomorphism $\operatorname{Gal}(L/K) \cong \operatorname{Gal}(L_1/K_1)$ that identifies the ramification groups of the two extensions, in the lower numbering of [Ramification groups of a finite Galois extension of local fields](../../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md) and in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), and the residue field of $K_1$, a finite extension of $k_0$, is quasi-finite. This is the reduction in Fontaine–Ouyang's proof of their Proposition 1.85.

## Depends on

- [Ramification groups of a finite Galois extension of local fields](../../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md), for the groups $G_i$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $G^v$

## Proof depends on

- [Ramification groups after completed unramified base change](ramification-groups-after-completed-unramified-base-change.md), for the identification of the ramification groups along an unramified base change, by a generator of the rings of integers
- [Quasi-finite subfields of an algebraically closed field](../../../../../../../../FieldTheory/galois-theory/infinite-galois-theory-and-absolute-galois-groups/quasi-finite-subfields-of-an-algebraically-closed-field.md), for the field $k_0$ and for the residue field of $K_1$
- [Finite extensions of a complete field and of a dense Henselian subfield](../../../../../../../p-adic-numbers/roots-of-p-adic-polynomials/krasner-s-lemma/finite-extensions-over-a-dense-henselian-subfield.md), for the descent from $W(k)[1/p]$ to the union of the fields $W(k')[1/p]$ for the finite extensions $k'$ of $k_0$ in $k$
- [Teichmüller expansion of Witt vectors over a perfect ring](../../ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md), for the density of this union in $W(k)[1/p]$

## Expansion

The steps of the proof have pages. The statement rests only on Fontaine–Ouyang's book draft, cited below as context. The draft cites Serre, *Local Fields*, Ex. 3, p. 192, for the field $k_0$ and Lemma 7, p. 89, for the descent (not read; unverified).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Proposition 1.85, p. 33.
