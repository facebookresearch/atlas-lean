# Relation algebras, simple relation algebras and their representations

A *relation algebra* is a structure $\mathfrak{A} = (A, +, \cdot, -, 1, 0, ;, {}^\smile, 1')$ such that, for all $x, y, z \in A$: $(A, +, \cdot, -, 1, 0)$ is a Boolean algebra; $x ; (y ; z) = (x ; y) ; z$; $x^{\smile\smile} = x$ and $x ; 1' = 1' ; x = x$; the operations $;$ and ${}^\smile$ distribute over $+$; and the *cycle law* holds: $x \cdot (y ; z) = 0$ if and only if $y \cdot (x ; z^\smile) = 0$, if and only if $z \cdot (y^\smile ; x) = 0$. The order $\le$ is that of the Boolean reduct, and an *atom* is a minimal nonzero element. A relation algebra is *simple* if every homomorphism from it to a relation algebra is injective or has a one-element image. The page assumes that a simple relation algebra has more than one element.

For a nonempty set $U$, the *full relation algebra on $U$* consists of all binary relations on $U$, with union, intersection, complement in $U \times U$, the relations $U \times U$ and $\varnothing$, composition $R ; S = \{(u, w) : (u, v) \in R \text{ and } (v, w) \in S \text{ for some } v \in U\}$, converse $R^\smile = \{(v, u) : (u, v) \in R\}$ and the identity relation on $U$ as $1'$. A simple relation algebra is *representable with base $U$* if it embeds into the full relation algebra on $U$, that is, if some injective homomorphism maps it into that algebra; it is *representable* if it is representable with some base, and *representable with a finite base* if it is representable with some finite base.

## Remarks

The source states:

> A relation algebra is a structure of form $\mathfrak{A} = (A, +, \cdot, -, 1, 0, ;, {}^\smile, 1')$ satisfying the following properties, for all $x, y, z \in A$:
>
> - $(A, +, \cdot, -, 1, 0)$ is a Boolean algebra
> - $x ; (y ; z) = (x ; y) ; z$
> - $x^{\smile\smile} = x$ and $x ; 1' = 1' ; x = x$
> - $;$ and ${}^\smile$ distribute over $+$ (thus they are monotone with respect to Boolean $\le$)
> - cycle law: $x \cdot (y ; z) = 0 \iff y \cdot (x ; z^\smile) = 0 \iff z \cdot (y^\smile ; x) = 0$.

(p. 4), and: "Note that this list of properties is not the “official” (equational) axiomatization for relation algebras: though it is equivalent, see Maddux [12] for a discussion. A relation algebra is atomic if its Boolean reduct is an atomic Boolean algebra. Thus, finite relation algebras are atomic. A relation algebra is simple if it has no non-trivial homomorphic images. It is well-known (cf. e.g., [12, Thm.17]) that a relation algebra $\mathfrak{A}$ is simple iff $1 ; a ; 1 = 1$ holds, for all $a \ne 0$ in $\mathfrak{A}$." (p. 5). The page reads "non-trivial homomorphic images" as the images under homomorphisms that are neither injective nor onto a one-element algebra, and adds the hypothesis that a simple relation algebra has more than one element.

The source states: "A natural example is the (simple) relation algebra of all subsets of $U \times U$, for some non-empty set $U$. Here $;$ is the composition (relative product) of binary relations, ${}^\smile$ is converse (inverse), and $1'$ is the identity relation on $U$. A simple relation algebra is called representable with base $U$ if it is embeddable into the relation algebra of all subsets of $U \times U$." (p. 5), and Lemma 6 speaks of an algebra "representable with a finite base" (p. 3).

## Depends on

- [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-algebra.md)

## Proof depends on

None.

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 3, pp. 4–5 (relation algebras, atoms, simplicity and representations), and Lemma 6, p. 3 (representations with a finite base).
