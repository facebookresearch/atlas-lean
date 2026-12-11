# Reduction of a totally ramified extension to a quasi-finite residue field

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field $k$ is perfect of characteristic $p$, and suppose that $k$ is algebraically closed; let $L/K$ be a totally ramified finite Galois extension with group $G$. Then there are a [quasi-finite](../../../../../../../FieldTheory/finite-fields/quasi-finite-fields/quasi-finite-field.md) field $k_0$ whose algebraic closure is $k$, a finite extension $K_1$ of $K_0 = W(k_0)[1/p]$ inside $K$, and a finite totally ramified Galois extension $L_1/K_1$ inside $L$ such that

1. $K/K_1$ is unramified, so that $L_1$ and $K$ are linearly disjoint over $K_1$, and
2. $L_1K = L$.

Then restriction to $L_1$ is an isomorphism $\operatorname{Gal}(L/K) \cong \operatorname{Gal}(L_1/K_1)$ that identifies the ramification groups of the two extensions, in the lower numbering of [Ramification groups of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md) and in the upper numbering of [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), and the residue field of $K_1$, a finite extension of $k_0$, is quasi-finite. This is the reduction in Fontaine–Ouyang's proof of their Proposition 1.85.

## Depends on

- [Ramification groups of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md), for the groups $G_i$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for the groups $G^v$
- [Quasi-finite field](../../../../../../../FieldTheory/finite-fields/quasi-finite-fields/quasi-finite-field.md), for $k_0$ and the residue field of $K_1$

## Proof depends on

- [An algebraically closed field of characteristic p is the algebraic closure of a quasi-finite subfield](../../../../../../../FieldTheory/finite-fields/quasi-finite-fields/algebraically-closed-fields-as-algebraic-closures-of-quasi-finite-subfields.md), for $k_0$
- [Descent of a totally ramified extension to a quasi-finite residue field](descent-to-a-quasi-finite-residue-field.md), for $K_1$, with residue field finite over $k_0$, and $L_1$ with $K/K_1$ unramified and $L_1K = L$
- [Ramification groups after a base change that keeps a uniformizer](ramification-groups-after-a-base-change-that-keeps-a-uniformizer.md), applied to $K_1 \subseteq K$ and $L_1$, for the linear disjointness and the identification of the Galois groups and of their ramification groups
- [A finite extension of a quasi-finite field is quasi-finite](../../../../../../../FieldTheory/finite-fields/quasi-finite-fields/finite-extensions-of-quasi-finite-fields.md), for the residue field of $K_1$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft, the authors' copy
  at <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, proof of Proposition 1.85, p. 33.
