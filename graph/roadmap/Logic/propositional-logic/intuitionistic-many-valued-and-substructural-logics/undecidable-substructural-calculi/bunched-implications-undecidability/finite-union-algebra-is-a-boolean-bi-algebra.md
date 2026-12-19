# The algebra of sets of finite sets of natural numbers is a Boolean BI-algebra

The algebra $\mathcal P_\omega(\mathbb N)^+$, the powerset of the commutative monoid of finite sets of natural numbers under union, is a Boolean BI-algebra.

The algebra $\mathcal P_\omega(\mathbb N)^+ = (\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \to, \mathcal P_\omega(\mathbb N), \varnothing, \ast, \mathrel{-\!\!\ast}, \{\varnothing\})$ of [sets of finite sets of natural numbers](finite-union-algebra.md) is a [Boolean BI-algebra](../../../../proof-theory/bunched-implications-foundations/bi-algebras.md): its reduct $(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \to, \mathcal P_\omega(\mathbb N), \varnothing)$ is a Boolean algebra, $(\mathcal P(\mathcal P_\omega(\mathbb N)), \ast, \{\varnothing\})$ is a commutative monoid, and $X \ast Y \subseteq Z$ holds exactly when $Y \subseteq X \mathrel{-\!\!\ast} Z$, for all $X, Y, Z \subseteq \mathcal P_\omega(\mathbb N)$.

## Remarks

The statement is part of Remark 3 of the source, which derives it from two facts: the Heyting reduct of $\mathcal P_\omega(\mathbb N)^+$ is Boolean, and $\mathcal P_\omega(\mathbb N)^+$ is the algebra of all subsets of a commutative monoid, which gives residuation, for which the source refers to Theorem 3.32 of its reference [10] (p. 46:4), N. Galatos, P. Jipsen, T. Kowalski and H. Ono, *Residuated Lattices: An Algebraic Glimpse at Substructural Logics*, Studies in Logic and the Foundations of Mathematics 151, Elsevier, 2007 (p. 46:22). By Definition 2 of the source, a BBI-algebra is a BI-algebra whose Heyting algebra reduct is Boolean (p. 46:3).

## Depends on

- [The algebra of sets of finite sets of natural numbers under union](finite-union-algebra.md)
- [BI-algebras](../../../../proof-theory/bunched-implications-foundations/bi-algebras.md)

## Proof depends on

- [Downward-closed sets of a preordered commutative monoid form a BI-algebra](../../../../proof-theory/bunched-implications-foundations/downsets-of-a-preordered-monoid-form-a-bi-algebra.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2 (p. 46:3) and Remark 3 (pp. 46:3–46:4); the references (p. 46:22).
