# Every class of disjointive distributive residuated lattices containing the algebra of sets of finite sets of natural numbers has an undecidable equational theory

The equational theory of every class of disjointive distributive residuated lattices that contains the algebra $\mathcal P_\omega(\mathbb N)^+$ is undecidable, already for the equations that set a formula built with meet, join, negation and the two divisions equal to the greatest element.

Let $\mathsf K$ be a class of [disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md) that contains $\mathcal P_\omega(\mathbb N)^+$, read as the disjointive distributive residuated lattice $(\mathcal P(\mathcal P_\omega(\mathbb N)), \cap, \cup, \mathcal P_\omega(\mathbb N), \varnothing, \neg, \ast, \backslash, /)$ with $\neg X = X \to \varnothing$, $X \backslash Y = X \mathrel{-\!\!\ast} Y$ and $Y / X = X \mathrel{-\!\!\ast} Y$, the [complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md), where $\to$, $\ast$ and $\mathrel{-\!\!\ast}$ are the operations of the algebra $\mathcal P_\omega(\mathbb N)^+$ of [sets of finite sets of natural numbers](finite-union-algebra.md). An equation $s \approx t$ between terms in the operations $\wedge, \vee, \top, \bot, \neg, \cdot, \backslash, /$ over the letters $p_0, p_1, \dots$ *holds in* $\mathsf K$ when $h(s) = h(t)$ for every $A \in \mathsf K$ and every assignment $h$ of elements of $A$ to the letters, extended to terms through the operations of $A$.

Then the equational theory of $\mathsf K$ is undecidable: the set of equations that hold in $\mathsf K$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) from their codes. This holds already for the equations $\varphi \approx \top$ in which $\varphi$ is a formula of the language $\{\wedge, \vee, \neg, \backslash, /\}$: no multi-stack machine decides, from the code of such a $\varphi$, whether $h(\varphi) = \top$ for every $A \in \mathsf K$ and every assignment $h$ in $A$.

The page assumes that formulas and equations are coded by natural numbers through codings computable in both directions: the code is computable from the formula or equation, and from a number one can compute whether it is a code and, if it is, of what.

## Remarks

The source states: "Theorem 10. Every class of disjointive distributive residuated lattices that contains $\mathcal P_\omega(\mathbb N)^+$ has an undecidable equational theory." and proves it: "Let $\mathsf K$ be the class and let $\mathcal W$ be a finite set of Wang tiles. By Lemma 9, if $\mathsf K \nvDash \phi_{\mathcal W}$, then $\mathcal W$ tiles $\mathbb N^2$. Conversely, by Lemma 8, if $\mathcal W$ tiles $\mathbb N^2$, then $\mathcal P_\omega(\mathbb N)^+ \nvDash \phi_{\mathcal W}$, so $\mathsf K \nvDash \phi_{\mathcal W}$. Thus, $\mathcal W$ tiles $\mathbb N^2$ iff $\mathsf K \nvDash \phi_{\mathcal W}$ (that is, iff $\mathsf K \nvDash \top \le \phi_{\mathcal W}$), whence the tiling problem reduces to the equational decision problem for $\mathsf K$." (p. 46:6). It reduces from "Theorem 7 ([1]). The tiling problem is undecidable." (p. 46:6), where "The (Wang) tiling problem takes as input a finite set of tiles $\mathcal W$ and asks whether $\mathcal W$ is a tiling." (p. 46:5) and "[1] Robert Berger. The Undecidability of the Domino Problem, volume 66 of Memoirs of the American Mathematical Society. American Mathematical Society, Providence, RI, 1966." (p. 46:21). It identifies the two forms: "We will show that it is undecidable whether, given input $\varphi$, $\mathsf{BI} \nvDash \varphi$ – i.e., that $\mathsf{BI}$ has an undecidable equational theory" (p. 46:4). The page adds the codings and the reading of $\mathcal P_\omega(\mathbb N)^+$ in the signature of disjointive distributive residuated lattices.

## Depends on

- [Disjointive distributive residuated lattices](disjointive-distributive-residuated-lattices.md)
- [The algebra of sets of finite sets of natural numbers under union](finite-union-algebra.md)
- [The algebra of sets of finite sets of natural numbers is the complex algebra of the union frame](finite-union-algebra-is-the-complex-algebra-of-the-union-frame.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling formula of a finite set of Wang tiles](tiling-formula.md)
- [The tiling formula of a finite set of Wang tiles is computable](tiling-formula-is-computable.md)
- [If a finite set of Wang tiles tiles ℕ × ℕ, the algebra of sets of finite sets of natural numbers refutes its tiling formula](tilings-make-the-finite-union-algebra-refute-the-tiling-formula.md)
- [If a disjointive distributive residuated lattice refutes the tiling formula of a finite set of Wang tiles, the set tiles ℕ × ℕ](refuting-disjointive-distributive-residuated-lattices-give-tilings.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, the paragraphs after Remark 3 (p. 46:4), Definition 6 (p. 46:5), and Theorem 7, Lemmas 8 and 9 and Theorem 10 with its proof (p. 46:6); the references (p. 46:21).
