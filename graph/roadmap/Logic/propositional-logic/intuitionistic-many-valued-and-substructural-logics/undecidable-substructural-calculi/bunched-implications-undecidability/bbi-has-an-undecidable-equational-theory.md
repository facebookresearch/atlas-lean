# The equational theory of Boolean BI-algebras is undecidable

The equational theory of the class of Boolean BI-algebras is undecidable, already for the equations that set a formula built with meet, join, negation and the multiplicative implication equal to the greatest element.

An equation $s \approx t$ between terms in the operations $\wedge, \vee, \to, \top, \bot, \ast, \mathrel{-\!\!\ast}, 1$ over the letters $p_0, p_1, \dots$ *holds in* every [Boolean BI-algebra](../../../../proof-theory/bunched-implications-foundations/bi-algebras.md) when $h(s) = h(t)$ for every Boolean BI-algebra $A$ and every assignment $h$ of elements of $A$ to the letters, extended to terms through the operations of $A$. The set of equations that hold in every Boolean BI-algebra is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) from their codes. This holds already for the equations $\varphi \approx \top$ in which $\varphi$ is built from the letters with $\wedge$, $\vee$, $\mathrel{-\!\!\ast}$ and $\neg$, where $\neg\psi$ stands for $\psi \to \bot$.

The page assumes that terms and equations are coded by natural numbers through codings computable in both directions.

## Remarks

The statement is Theorem 13 of the source (p. 46:6), obtained in the same way because $\mathcal P_\omega(\mathbb N)^+$ is a BBI-algebra; the source notes that the undecidability of BBI, Boolean bunched implication logic, was proved earlier in its references [22, 5, 23, 19] (p. 46:6). By Definition 2 of the source, a BBI-algebra is a BI-algebra whose Heyting algebra reduct is Boolean (p. 46:3). The page adds the codings.

## Depends on

- [BI-algebras](../../../../proof-theory/bunched-implications-foundations/bi-algebras.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every class of disjointive distributive residuated lattices containing the algebra of sets of finite sets of natural numbers has an undecidable equational theory](classes-containing-the-finite-union-algebra-are-undecidable.md)
- [BI-algebras are exactly the commutative GBI-algebras](bi-algebras-are-commutative-gbi-algebras.md)
- [GBI-algebras are disjointive distributive residuated lattices](gbi-algebras-are-disjointive-distributive-residuated-lattices.md)
- [The algebra of sets of finite sets of natural numbers is a Boolean BI-algebra](finite-union-algebra-is-a-boolean-bi-algebra.md)
- [The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md)
- [In a BI-algebra, a formula with the two divisions takes the value of its translation with the multiplicative implication](bi-algebras-evaluate-formulas-with-divisions-as-their-translations.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2 (p. 46:3) and the paragraph before Theorem 13 with Theorem 13 (p. 46:6).
