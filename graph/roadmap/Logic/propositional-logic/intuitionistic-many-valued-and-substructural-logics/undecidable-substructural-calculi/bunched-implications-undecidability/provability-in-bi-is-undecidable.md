# Provability in the logic of bunched implications is undecidable

There is no algorithm that decides, for a proposition of the logic of bunched implications BI, whether the sequent with antecedent $\top$ and succedent that proposition is provable in the sequent calculus LBI; this holds already for propositions built from letters with additive conjunction and disjunction, the multiplicative implication and intuitionistic negation.

Let $\varphi$ range over the [BI propositions](../../../../proof-theory/bunched-implications-foundations/formulas-and-bunches-of-bi.md) over the propositional letters $p_0, p_1, \dots$, coded by natural numbers through a coding computable in both directions (the code is computable from the proposition, and from a number one can compute whether it is a code and, if it is, of what). Then the set of propositions $\varphi$ such that the sequent $\top \vdash \varphi$, whose antecedent bunch is the proposition $\top$, is provable in the [sequent calculus LBI](../../../../proof-theory/bunched-implications-foundations/sequent-calculus-lbi.md) is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) from their codes. This holds already for the propositions $\varphi$ built from the letters with $\wedge$, $\vee$, $\mathrel{-\!\!\ast}$ and $\neg$, where $\neg\psi$ stands for $\psi \to \bot$.

The page assumes the coding of propositions.

## Remarks

The statement is Theorem 11 of the source (p. 46:6), whose proof notes that $\mathcal P_\omega(\mathbb N)^+$ is a BI-algebra and that every BI-algebra is a disjointive distributive residuated lattice, so that Theorem 10 applies, and concludes through (1), $\nvdash \top \Rightarrow \varphi$ iff $\mathsf{BI} \nvDash \varphi$ (p. 46:4), that derivability of $\top \Rightarrow \varphi$ in the BI calculus is undecidable (p. 46:6). On the fragment, the source says that for BI the result concerns $\vdash \top \Rightarrow \varphi$ (or $\vdash \varnothing_+ \Rightarrow \varphi$) for inputs $\varphi$ in $\{\top, \bot, \wedge, \vee, \neg, \mathrel{-\!\!\ast}\}$ with $\neg\alpha := \alpha \to \bot$ (p. 46:5); that it holds even without the bounds, for $\{\wedge, \vee, \neg, \mathrel{-\!\!\ast}\}$, in which $\bot$ and $\top$ are definable as $x \wedge \neg x$ and $\bot \mathrel{-\!\!\ast} \bot$ (footnote 2, p. 46:5); and that the tiling formulas use only $\{\wedge, \vee, \neg, \backslash, /\}$, which amounts to $\{\wedge, \vee, \neg, \mathrel{-\!\!\ast}\}$ in the commutative setting, so that undecidability holds already for this fragment (p. 46:6). The source writes sequents $\Gamma \Rightarrow \varphi$ and the multiplicative unit as $1$; its calculus (Figure 1, p. 46:3) is LBI. The page adds the coding of propositions.

## Depends on

- [Formulas and bunches of BI](../../../../proof-theory/bunched-implications-foundations/formulas-and-bunches-of-bi.md)
- [The sequent calculus LBI](../../../../proof-theory/bunched-implications-foundations/sequent-calculus-lbi.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every class of disjointive distributive residuated lattices containing the algebra of sets of finite sets of natural numbers has an undecidable equational theory](classes-containing-the-finite-union-algebra-are-undecidable.md)
- [BI-algebras are exactly the commutative GBI-algebras](bi-algebras-are-commutative-gbi-algebras.md)
- [GBI-algebras are disjointive distributive residuated lattices](gbi-algebras-are-disjointive-distributive-residuated-lattices.md)
- [The algebra of sets of finite sets of natural numbers is a Boolean BI-algebra](finite-union-algebra-is-a-boolean-bi-algebra.md)
- [The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md)
- [In a BI-algebra, a formula with the two divisions takes the value of its translation with the multiplicative implication](bi-algebras-evaluate-formulas-with-divisions-as-their-translations.md)
- [Soundness and completeness of BI for BI-algebras](../../../../proof-theory/bunched-implications-foundations/soundness-and-completeness-for-bi-algebras.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, Figure 1 and Definition 1 (p. 46:3), display (1) and the paragraph before it (p. 46:4), the paragraph before Definition 6 with footnote 2 (p. 46:5), and Theorem 11 with its proof and the paragraph after it (p. 46:6).
