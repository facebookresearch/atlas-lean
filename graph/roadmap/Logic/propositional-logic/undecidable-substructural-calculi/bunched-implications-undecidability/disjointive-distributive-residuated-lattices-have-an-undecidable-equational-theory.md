# The equational theory of disjointive distributive residuated lattices is undecidable

The equational theory of the class of all disjointive distributive residuated lattices is undecidable, already for the equations that set a formula built with meet, join, negation and the two divisions equal to the greatest element.

An equation $s \approx t$ between terms in the operations $\wedge, \vee, \top, \bot, \neg, \cdot, \backslash, /$ over the letters $p_0, p_1, \dots$ *holds in* every [disjointive distributive residuated lattice](disjointive-distributive-residuated-lattices.md) when $h(s) = h(t)$ for every such lattice $A$ and every assignment $h$ of elements of $A$ to the letters, extended to terms through the operations of $A$. The set of equations that hold in every disjointive distributive residuated lattice is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) from their codes. This holds already for the equations $\varphi \approx \top$ in which $\varphi$ is a formula of the language $\{\wedge, \vee, \neg, \backslash, /\}$.

The page assumes that terms and equations are coded by natural numbers through codings computable in both directions.

## Remarks

The source states: "In contrast, from Theorem 10, it follows that the variety of disjointive distributive residuated lattices (with or without a multiplicative unit 1) has an undecidable equational theory." and "Theorem 14. The variety of disjointive distributive residuated lattices has an undecidable equational theory." (p. 46:7). The page states the case without unit, the signature of the source's Definition 5, and adds the codings.

## Depends on

- [Disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every class of disjointive distributive residuated lattices containing the algebra of sets of finite sets of natural numbers has an undecidable equational theory](classes-containing-the-finite-union-algebra-are-undecidable.md)
- [The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md)
- [The complex algebra of a disjointive associative frame is a disjointive distributive residuated lattice](complex-algebras-are-disjointive-distributive-residuated-lattices.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Definition 5 (p. 46:5) and the paragraph before Theorem 14 with Theorem 14 (p. 46:7).
