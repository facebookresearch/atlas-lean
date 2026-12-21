# Relation algebras, simple relation algebras and their representations

A *relation algebra* is a structure $\mathfrak{A} = (A, +, \cdot, -, 1, 0, ;, {}^\smile, 1')$ such that, for all $x, y, z \in A$: $(A, +, \cdot, -, 1, 0)$ is a Boolean algebra; $x ; (y ; z) = (x ; y) ; z$; $x^{\smile\smile} = x$ and $x ; 1' = 1' ; x = x$; the operations $;$ and ${}^\smile$ distribute over $+$; and the *cycle law* holds: $x \cdot (y ; z) = 0$ if and only if $y \cdot (x ; z^\smile) = 0$, if and only if $z \cdot (y^\smile ; x) = 0$. The order $\le$ is that of the Boolean reduct, and an *atom* is a minimal nonzero element. A relation algebra is *simple* if every homomorphism from it to a relation algebra is injective or has a one-element image. The page assumes that a simple relation algebra has more than one element.

For a nonempty set $U$, the *full relation algebra on $U$* consists of all binary relations on $U$, with union, intersection, complement in $U \times U$, the relations $U \times U$ and $\varnothing$, composition $R ; S = \{(u, w) : (u, v) \in R \text{ and } (v, w) \in S \text{ for some } v \in U\}$, converse $R^\smile = \{(v, u) : (u, v) \in R\}$ and the identity relation on $U$ as $1'$. A simple relation algebra is *representable with base $U$* if it embeds into the full relation algebra on $U$, that is, if some injective homomorphism maps it into that algebra; it is *representable* if it is representable with some base, and *representable with a finite base* if it is representable with some finite base.

## Remarks

On p. 4 the source defines a relation algebra as a structure $\mathfrak{A} = (A, +, \cdot, -, 1, 0, ;, {}^\smile, 1')$ in which, for all $x, y, z \in A$: $(A, +, \cdot, -, 1, 0)$ is a Boolean algebra; $x ; (y ; z) = (x ; y) ; z$; $x^{\smile\smile} = x$ and $x ; 1' = 1' ; x = x$; $;$ and ${}^\smile$ distribute over $+$, and so are monotone for the Boolean order $\le$; and the cycle law $x \cdot (y ; z) = 0 \iff y \cdot (x ; z^\smile) = 0 \iff z \cdot (y^\smile ; x) = 0$ holds.

On p. 5 the source adds that this list, though equivalent to it, is not the official equational axiomatization of relation algebras (for which it refers to Maddux [12]). It calls a relation algebra atomic when its Boolean reduct is an atomic Boolean algebra, so that finite relation algebras are atomic, and simple when it has no non-trivial homomorphic images; and it recalls the known fact (e.g. [12, Thm.17]) that $\mathfrak{A}$ is simple exactly when $1 ; a ; 1 = 1$ for every $a \ne 0$ in $\mathfrak{A}$. The page takes the source's non-trivial homomorphic images to be images by homomorphisms that are not one-to-one and whose image has more than one element, and it assumes that a simple relation algebra is not the one-element algebra.

The source's natural example (p. 5) is the simple relation algebra of all subsets of $U \times U$ for a non-empty set $U$, with $;$ the composition (relative product) of binary relations, ${}^\smile$ the converse (inverse) and $1'$ the identity relation on $U$; it calls a simple relation algebra representable with base $U$ when it embeds into this algebra, and its Lemma 6 refers to algebras representable with a finite base (p. 3).

## Depends on

- [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)

## Proof depends on

None.

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 3, pp. 4–5 (relation algebras, atoms, simplicity and representations), and Lemma 6, p. 3 (representations with a finite base).
