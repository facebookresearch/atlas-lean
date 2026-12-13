# The point algebra

The *point algebra* is the structure $\mathfrak{P} = (P, +, \cdot, -, 1, 0, ;, {}^\smile, 1')$, in the signature of [relation algebras](relation-algebras.md), defined as follows. Its *atoms* are three distinct symbols $1'$, $<$ and $>$, and $P$ is the set of all subsets of $\{1', <, >\}$, each atom $a$ being identified with the one-element set $\{a\}$. The operations $+$, $\cdot$ and $-$ are union, intersection and complement relative to $1 = \{1', <, >\}$, and $0 = \varnothing$, so that $(P, +, \cdot, -, 1, 0)$ is the Boolean algebra of these subsets, and the identity element $1'$ is the atom $1'$. Converse and composition are given on atoms by ${1'}^\smile = 1'$, $<^\smile = >$, $>^\smile = <$ and the table

$$
\begin{array}{c|ccc}
a ; b & b = 1' & b = < & b = > \\ \hline
a = 1' & 1' & < & > \\
a = < & < & < & 1 \\
a = > & > & 1 & >
\end{array}
$$

and on all elements by $x^\smile = \{a^\smile : a \in x\}$ and $x ; y = \bigcup \{a ; b : a \in x,\ b \in y\}$, for $x, y \in P$.

## Remarks

Hirsch states: "Let $\mathcal{P}$ be the “point algebra” consisting of three atoms $1'$, $<$ and $>$ with $<^\smile = >$ and composition defined by $< ; < = <$ and $< ; > = 1$." (Hirsch, p. 270). Hirsch, Hodkinson and Kurucz name the algebra in the proof of their Theorem 4: "e.g., the linear or point relation algebra, cf. Maddux [12, §2]" (Hirsch, Hodkinson and Kurucz, p. 6).

Andréka and Maddux list type #10 of the small relation algebras as follows: "#10 Representative: $\mathfrak{Sg}^{(\mathfrak{Re}\,\mathbb{Q})}\{L\}$. Spectrum: $\{\kappa : \omega \le \kappa\}$. Atoms: $1'$, $a$, $\breve a$. Cycles: $[1', 1', 1']$, $[1', a, a]$, $[a, 1', a]$, $[a, a, a]$." (Andréka and Maddux, p. 553), where "Let $\mathbb{Q}$ be the set of rational numbers, and let $L = \{\langle x, y\rangle : x, y \in \mathbb{Q},\ x < y\}$." (p. 552). Of the list they state: "Pairs of antisymmetric atoms are denoted by $a$, $\breve a$, and $b$, $\breve b$, etc., while symmetric atoms are denoted by just $a$, $b$, etc., since they coincide with their converses. Thus $1'$ and ${}^\smile$ are determined by the list of atoms." (p. 553). Of cycles they state: "Suppose $\mathfrak{A}$ is a finite relation algebra. Then $C(\mathfrak{A}) = \{\langle a, b, c\rangle : a, b, c \in \mathrm{At}\mathfrak{A},\ a ; b \ge c\}$. The triples in $C(\mathfrak{A})$ are called cycles. For any atoms $a$, $b$, $c$, $[a, b, c] = \{\langle a, b, c\rangle, \langle \breve a, c, b\rangle, \langle b, \breve c, \breve a\rangle, \langle \breve b, \breve a, \breve c\rangle, \langle \breve c, a, \breve b\rangle, \langle c, \breve b, a\rangle\}$." and "The cycles completely determine the operation $;$, since $a ; b = \sum\{c : \langle a, b, c\rangle \in C(\mathfrak{A})\}$ for all atoms $a$, $b$." (p. 552).

The page writes $<$ for the atom $a$ and $>$ for $\breve a$, and its table is the one these cycles give. It follows the cycles rather than the printed table of type #10 (Andréka and Maddux, p. 554), whose row for $\breve a$ reads $\breve a$, $1$, $a$.

## Depends on

- [Relation algebras, simple relation algebras and their representations](relation-algebras.md)
- [Boolean algebra](../../../../../Order/lattices-boolean-algebras/boolean-algebra.md)

## Proof depends on

None.

## Sources

- R. Hirsch, "Relation algebras of intervals", *Artificial Intelligence* 83(2), 1996, pp. 267–295, [doi:10.1016/0004-3702(95)00042-9](https://doi.org/10.1016/0004-3702(95)00042-9); read in the publisher's open-archive version on ScienceDirect, through the article page's full text of the printed pages, whose page numbers are used: Section 2, p. 270 (the point algebra, among the examples).
- H. Andréka and R. D. Maddux, "Representations for small relation algebras", *Notre Dame Journal of Formal Logic* 35(4), 1994, pp. 550–562, [doi:10.1305/ndjfl/1040408612](https://doi.org/10.1305/ndjfl/1040408612); read in the publisher's open-access PDF on Project Euclid, whose page numbers are used: Section 3, p. 552 (cycles, and the relation $L$), p. 553 (type #10) and p. 554 (its printed table).
- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 3, proof of Theorem 4, p. 6 (the algebra named in the proof).
