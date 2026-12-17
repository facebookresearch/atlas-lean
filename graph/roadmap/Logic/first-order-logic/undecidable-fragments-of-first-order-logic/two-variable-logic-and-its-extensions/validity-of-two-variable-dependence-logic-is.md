# Validity of two-variable dependence logic is undecidable

Although satisfiability of two-variable dependence logic is decidable, its validity problem is Σ⁰₁-hard, hence undecidable, because dependence logic is not closed under negation.

**Theorem (Kontinen, Kuusisto and Virtema).** Formulas of first-order logic in negation normal form over a relational vocabulary are evaluated in *team semantics*: a team $X$ is a set of assignments into a model $\mathfrak A$; literals hold in $X$ if they hold under every $s \in X$; $\psi \wedge \varphi$ holds if both hold; $\psi \vee \varphi$ holds if $X = Y \cup Z$ with $\mathfrak A \models_Y \psi$ and $\mathfrak A \models_Z \varphi$; $\exists x\,\psi$ holds if $\psi$ holds in $X[F/x]$ for some $F : X \to \mathcal P(A) \setminus \{\emptyset\}$; and $\forall x\,\psi$ holds if $\psi$ holds in $X[A/x]$. *Dependence logic* adds atoms $=\!(x_1, \ldots, x_n, y)$, true in $X$ iff any two assignments in $X$ agreeing on $x_1, \ldots, x_n$ agree on $y$. A sentence is true in $\mathfrak A$ if it holds in the team $\{\emptyset\}$, and *valid* if it is true in every model. Let $\mathcal D^2$ be the fragment of dependence logic with only the variables $x$ and $y$. The validity problem for $\mathcal D^2$ is undecidable, more precisely $\Sigma^0_1$-hard (Theorem 18 of the source).

The satisfiability and finite satisfiability problems of $\mathcal D^2$ are NEXPTIME-complete, as are those of the two-variable fragments of inclusion, exclusion, inclusion/exclusion and independence logic (Theorem 9). The source also shows that satisfiability of the prefix class $\exists^3\forall$ with a single generalized inclusion-type atom is undecidable, by translating the Kahr class $\forall\exists\forall$ (Theorem 22).

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Two-variable first-order test for non-tilability](two-variable-nontilability-test.md)
- [Quadrant non-tilability is equivalent to non-tilability of all striped gridlike structures](nontilability-of-striped-gridlike-structures.md)

## Expansion

The complexity input is the $\Pi^0_1$-completeness of tiling the quadrant $\mathbb N^2$ (Theorem 10, attributed to Berger), which gives $\Sigma^0_1$-completeness of the complementary non-tiling problem on the same finite nonempty tile sets (Corollary 11). The existing undecidability link does not supply that completeness claim.

The dependence-logic step is to detect failure of the gridlike square condition with a two-variable sentence under the striping condition and the hypothesis that the interpretation of $U$ has exactly two elements (Lemma 16). Combining this test with tests for failures of seriality, the singleton and union requirements on $P,Q,U$, and the stripe conditions gives a $\mathcal D^2$ sentence $\varphi_{\mathrm{non\text{-}grid}}$ that is false exactly on striped gridlike structures (Lemma 17).

The final step (Theorem 18) uses the first-order sentence $\varphi_T$ from Lemma 12, with tile predicates fresh for the striped vocabulary. A disjunction of sentences is true under team semantics exactly when at least one disjunct is true. Thus validity of $\varphi_{\mathrm{non\text{-}grid}}\vee\varphi_T$ is equivalent to truth of $\varphi_T$ in every tile-predicate expansion of every striped gridlike structure. Lemma 12 converts this to non-tilability of all their $\{H,V\}$-reducts, and Lemma 15 identifies that condition with non-tilability of the quadrant.

## Sources

- J. Kontinen, A. Kuusisto and J. Virtema, "Decidability of Predicate Logics with Team Semantics", in *41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016)*, Leibniz International Proceedings in Informatics 58, Schloss Dagstuhl, 2016, paper 60, <https://doi.org/10.4230/LIPIcs.MFCS.2016.60>; numbers from arXiv:1410.5037v2, <https://arxiv.org/abs/1410.5037v2>: Definition 1 (lax team semantics), Section 2 (dependence atoms), Theorem 9, Sections 4 and 5 (Theorem 10, Corollary 11 and Lemmas 12 and 15 in Section 4; Lemma 17 and Theorem 18 in Section 5) and Theorem 22.
