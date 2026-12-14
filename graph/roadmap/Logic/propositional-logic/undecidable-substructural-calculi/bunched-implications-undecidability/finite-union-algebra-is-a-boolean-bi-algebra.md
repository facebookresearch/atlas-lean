# The algebra of sets of finite sets of natural numbers is a Boolean BI-algebra

The algebra $\mathcal P_\omega(\mathbb N)^+$, the powerset of the commutative monoid of finite sets of natural numbers under union, is a Boolean BI-algebra.

The algebra $\mathcal P_\omega(\mathbb N)^+ = (\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \to, \mathcal P_\omega(\mathbb N), \varnothing, \ast, \mathrel{-\!\!\ast}, \{\varnothing\})$ of [sets of finite sets of natural numbers](finite-union-algebra.md) is a [Boolean BI-algebra](../../../proof-theory/bunched-implications-foundations/bi-algebras.md): its reduct $(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \to, \mathcal P_\omega(\mathbb N), \varnothing)$ is a Boolean algebra, $(\mathcal P(\mathcal P_\omega(\mathbb N)), \ast, \{\varnothing\})$ is a commutative monoid, and $X \ast Y \subseteq Z$ holds exactly when $Y \subseteq X \mathrel{-\!\!\ast} Z$, for all $X, Y, Z \subseteq \mathcal P_\omega(\mathbb N)$.

## Remarks

The source states: "That $\mathcal P_\omega(\mathbb N)^+$ is a BBI-algebra follows from the fact that it has a Boolean reduct and it is the powerset algebra of a commutative monoid, so residuation holds (cf., e.g., Theorem 3.32 of [10])." (Remark 3, p. 46:4), where "[10] Nikolaos Galatos, Peter Jipsen, Tomasz Kowalski, and Hiroakira Ono. Residuated Lattices: An Algebraic Glimpse at Substructural Logics. Number 151 in Studies in Logic and the Foundations of Mathematics. Elsevier, 2007." (p. 46:22), and "A BBI-algebra is a BI-algebra where the underlying Heyting algebra is Boolean." (Definition 2, p. 46:3).

## Depends on

- [The algebra of sets of finite sets of natural numbers under union](finite-union-algebra.md)
- [BI-algebras](../../../proof-theory/bunched-implications-foundations/bi-algebras.md)

## Proof depends on

- [Downward-closed sets of a preordered commutative monoid form a BI-algebra](../../../proof-theory/bunched-implications-foundations/downsets-of-a-preordered-monoid-form-a-bi-algebra.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2 (p. 46:3) and Remark 3 (pp. 46:3–46:4); the references (p. 46:22).
