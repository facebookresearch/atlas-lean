# Every class of disjointive distributive residuated lattices containing the algebra of sets of finite sets of natural numbers has an undecidable equational theory

The equational theory of any class of disjointive distributive residuated lattices to which the algebra $\mathcal P_\omega(\mathbb N)^+$ belongs is undecidable, already for the equations that set a formula built with meet, join, negation and the two divisions equal to the greatest element.

Let $\mathsf K$ be a class of [disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md) that contains $\mathcal P_\omega(\mathbb N)^+$, read as the disjointive distributive residuated lattice $(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \mathcal P_\omega(\mathbb N), \varnothing, \neg, \ast, \backslash, /)$ with $\neg X = X \to \varnothing$, $X \backslash Y = X \mathrel{-\!\!\ast} Y$ and $Y / X = X \mathrel{-\!\!\ast} Y$, the [complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md), where $\to$, $\ast$ and $\mathrel{-\!\!\ast}$ are the operations of the algebra $\mathcal P_\omega(\mathbb N)^+$ of [sets of finite sets of natural numbers](finite-union-algebra.md). An equation $s \approx t$ between terms in the operations $\wedge, \vee, \top, \bot, \neg, \cdot, \backslash, /$ over the letters $p_0, p_1, \dots$ *holds in* $\mathsf K$ when $h(s) = h(t)$ for every $A \in \mathsf K$ and every assignment $h$ of elements of $A$ to the letters, extended to terms through the operations of $A$.

Then the equational theory of $\mathsf K$ is undecidable: the set of equations that hold in $\mathsf K$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) from their codes. This holds already for the equations $\varphi \approx \top$ in which $\varphi$ is a formula of the language $\{\wedge, \vee, \neg, \backslash, /\}$: no multi-stack machine decides, from the code of such a $\varphi$, whether $h(\varphi) = \top$ for every $A \in \mathsf K$ and every assignment $h$ in $A$.

The page assumes that formulas and equations are coded by natural numbers through codings computable in both directions: the code is computable from the formula or equation, and from a number one can compute whether it is a code and, if it is, of what.

## Remarks

The statement is Theorem 10 of the source (p. 46:6). In its proof, for the class $\mathsf K$ and a finite set $\mathcal W$ of Wang tiles, Lemma 9 shows that $\mathcal W$ tiles $\mathbb N^2$ if $\mathsf K \nvDash \phi_{\mathcal W}$, and Lemma 8 that $\mathcal P_\omega(\mathbb N)^+ \nvDash \phi_{\mathcal W}$, hence $\mathsf K \nvDash \phi_{\mathcal W}$, if $\mathcal W$ tiles $\mathbb N^2$; so $\mathcal W$ tiles $\mathbb N^2$ exactly when $\mathsf K \nvDash \top \le \phi_{\mathcal W}$, and the tiling problem reduces to the decision problem for the equations of $\mathsf K$ (p. 46:6). The reduction starts from Theorem 7 of the source, the undecidability of the tiling problem, which asks whether a given finite set of tiles admits a tiling (p. 46:5), credited to its reference [1], R. Berger, *The Undecidability of the Domino Problem*, Memoirs of the American Mathematical Society 66, American Mathematical Society, Providence, RI, 1966 (pp. 46:6 and 46:21). The source identifies the two forms: deciding $\mathsf{BI} \nvDash \varphi$ for a given $\varphi$ and deciding which equations hold in $\mathsf{BI}$ (p. 46:4). The page adds the codings and the reading of $\mathcal P_\omega(\mathbb N)^+$ in the signature of disjointive distributive residuated lattices.

## Depends on

- [Disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md)
- [The algebra of sets of finite sets of natural numbers under union](finite-union-algebra.md)
- [The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling formula of a finite set of Wang tiles](tiling-formula.md)
- [The tiling formula of a finite set of Wang tiles is computable](tiling-formula-is-computable.md)
- [If a finite set of Wang tiles tiles ℕ × ℕ, the algebra of sets of finite sets of natural numbers refutes its tiling formula](tilings-make-the-finite-union-algebra-refute-the-tiling-formula.md)
- [If a disjointive distributive residuated lattice refutes the tiling formula of a finite set of Wang tiles, the set tiles ℕ × ℕ](refuting-disjointive-distributive-residuated-lattices-give-tilings.md)
- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, the paragraphs after Remark 3 (p. 46:4), Definition 6 (p. 46:5), and Theorem 7, Lemmas 8 and 9 and Theorem 10 with its proof (p. 46:6); the references (p. 46:21).
