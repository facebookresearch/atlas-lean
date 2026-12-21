# The point algebra is a finite simple relation algebra that is representable, and only with an infinite base

The [point algebra](point-algebra.md) $\mathfrak{P}$ is a finite simple [relation algebra](simple-relation-algebras.md), and it is representable with base $\mathbb{Q}$: the map $h$ that sends each element $x$ of $\mathfrak{P}$ to the union of the relations $h(a)$ for the atoms $a \in x$, where $h(1')$ is the identity relation on $\mathbb{Q}$, $h(<) = \{(u, v) \in \mathbb{Q} \times \mathbb{Q} : u < v\}$ and $h(>) = \{(u, v) \in \mathbb{Q} \times \mathbb{Q} : u > v\}$, is an injective homomorphism from $\mathfrak{P}$ into the full relation algebra on $\mathbb{Q}$. Every set $U$ such that $\mathfrak{P}$ is representable with base $U$ is infinite.

See [Simple relation algebras](simple-relation-algebras.md) for simplicity and [Representation on a given base](representation-on-a-given-base.md) for the full relation algebra and the embedding condition.

## Remarks

The source's claims beyond the statement above. Hirsch, Hodkinson and Kurucz use, in the proof of their Theorem 4, a finite simple relation algebra that is representable but has no representation on a finite base, and give the linear or point relation algebra as an example, citing Maddux [12, §2] (Hirsch, Hodkinson and Kurucz, p. 6).

Andréka and Maddux call a relation algebra small when it has at most eight elements, and a representation of $\mathfrak{A}$ on $U$ an embedding of $\mathfrak{A}$ into $\mathfrak{Re}\,U$, whose elements are all the binary relations on $U$ (Andréka and Maddux, p. 550). They list type #10 among the small relation algebras that are simple and specify each representation by the images of the atoms (p. 555); for type #10 these images are $Id_{\mathbb{Q}}$, $L$ and $L^{-1}$ for $1'$, $a$ and $\breve a$, where $L = \{\langle x, y\rangle : x, y \in \mathbb{Q},\ x < y\}$ (p. 552). Their Theorem 4.1(v) gives, for a representation $I$ of a type #10 algebra on $U$, that $U$ is infinite, that $I$ is unique when $U$ is countably infinite, and that the spectrum of the algebra consists of all infinite cardinals (p. 556); they explain part (v) by the remark that the theory of such an algebra makes $I(a)$ a dense linear order on $U$ without endpoints (p. 556). They add that every dense linear order without endpoints generates a relation algebra of type #10, which therefore shares the spectrum of the theory of such orders and its categoricity in power $\omega$ (p. 556). Hirsch notes that the composition table of $\mathcal{P}$ makes every representation of it a dense linear order without endpoints; consequently its countable representations are all isomorphic to the rationals in their usual order, and Hirsch adds that this representation is normal (p. 270).

## Depends on

- [The point algebra](point-algebra.md)
- [Simple relation algebras](simple-relation-algebras.md)
- [Representation on a given base](representation-on-a-given-base.md)

## Proof depends on

- [Dense linear order without endpoints](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/is-dense-linear-order-without-endpoints.md)

## Sources

- H. Andréka and R. D. Maddux, "Representations for small relation algebras", *Notre Dame Journal of Formal Logic* 35(4), 1994, pp. 550–562, [doi:10.1305/ndjfl/1040408612](https://doi.org/10.1305/ndjfl/1040408612); read in the publisher's open-access PDF on Project Euclid, whose page numbers are used: Section 1, p. 550 (small relation algebras and representations), Section 3, p. 552 (the relation $L$), and Section 4, p. 555 (the simple types and their representations) and p. 556 (Theorem 4.1(v) and the remark on it).
- R. Hirsch, I. Hodkinson and A. Kurucz, *On modal logics between K × K × K and S5 × S5 × S5*, *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators refer to that preprint: Section 3, proof of Theorem 4, p. 6.
- R. Hirsch, "Relation algebras of intervals", *Artificial Intelligence* 83(2), 1996, pp. 267–295, [doi:10.1016/0004-3702(95)00042-9](https://doi.org/10.1016/0004-3702(95)00042-9); read in the publisher's open-archive version on ScienceDirect, through the article page's full text of the printed pages, whose page numbers are used: Section 2, p. 270 (the point algebra and its representations).
