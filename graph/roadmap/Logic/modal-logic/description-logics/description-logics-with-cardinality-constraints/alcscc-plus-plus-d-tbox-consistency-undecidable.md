# Consistency of ALCSCC++(D) TBoxes is undecidable for infinite JD concrete domains

**Theorem (Baader, Borgwardt, De Bortoli and Koopmann).** Let $\mathcal D$ be a concrete domain whose domain set is infinite and that is JD. Then consistency of $\mathcal{ALCSCC}^{++}(\mathcal D)$ TBoxes is undecidable.

Here a *concrete domain* $\mathcal D = (D, P_1^{\mathcal D}, P_2^{\mathcal D}, \ldots)$ is a nonempty set $D$, its domain set, with a relation $P_i^{\mathcal D} \subseteq D^{k_i}$ for each predicate $P_i$ of arity $k_i$ of a nonempty, countable relational signature; it is *JD* if equality on $D$ is defined by some first-order formula $\varphi_=(x, y)$ over its signature that contains neither quantifiers nor the equality symbol, as on the page [The description logic ALCSCC](the-description-logic-alcscc.md). Concepts of $\mathcal{ALCSCC}^{++}(\mathcal D)$ are built from concept names with $\neg$, $\sqcap$, $\sqcup$ and sat-restrictions $\mathrm{sat}(\mathit{con})$, where $\mathit{con}$ is a QFBAPA constraint, set or numerical, without integer variables, whose set variables are role names, concepts and *feature roles* $P(\alpha_1, \ldots, \alpha_k)$, with $P$ a $k$-ary predicate of $\mathcal D$ and each *feature pointer* $\alpha_i$ either $f$ or $\mathit{next}\,f$ for a feature name $f$. Without feature roles these are the concepts of [ALCSCC++](alcscc-with-global-and-local-cardinality.md).

A [finite interpretation](finite-interpretation.md) $\mathcal I$ has a finite nonempty domain $\Delta^{\mathcal I}$, sets $A^{\mathcal I} \subseteq \Delta^{\mathcal I}$ and relations $r^{\mathcal I} \subseteq \Delta^{\mathcal I} \times \Delta^{\mathcal I}$ for concept and role names; here it comes together with a partial function $f^{\mathcal I}$ from $\Delta^{\mathcal I}$ to $D$ for each feature name $f$. A feature role $\gamma = P(\alpha_1, \ldots, \alpha_k)$ denotes the relation $\gamma^{\mathcal I}$ that contains $(d, e)$ exactly when the values $c_i = f_i^{\mathcal I}(d)$ for $\alpha_i = f_i$ and $c_i = f_i^{\mathcal I}(e)$ for $\alpha_i = \mathit{next}\,f_i$ are all defined and $(c_1, \ldots, c_k) \in P^{\mathcal D}$. An element $d$ belongs to $\mathrm{sat}(\mathit{con})^{\mathcal I}$ when $\mathit{con}$ holds under the assignment that maps the universe $\mathcal U$ to $\Delta^{\mathcal I}$, each concept $C$ to $C^{\mathcal I}$, each role name $r$ to $r^{\mathcal I}(d) = \{e : (d, e) \in r^{\mathcal I}\}$ and each feature role $\gamma$ to $\gamma^{\mathcal I}(d) = \{e : (d, e) \in \gamma^{\mathcal I}\}$; $\neg$, $\sqcap$ and $\sqcup$ denote complement in $\Delta^{\mathcal I}$, intersection and union. A *TBox* is a finite collection of concept inclusions $C \sqsubseteq E$ between such concepts; a *model* of it is a finite interpretation with $C^{\mathcal I} \subseteq E^{\mathcal I}$ for each of its inclusions, and it is *consistent* when a model of it exists.

The page assumes that $\mathcal D$ is fixed, that concept, role and feature names are taken from three fixed countably infinite sets $\{A_0, A_1, \ldots\}$, $\{r_0, r_1, \ldots\}$ and $\{f_0, f_1, \ldots\}$, and that TBoxes, written with these names and the predicates $P_1, P_2, \ldots$ of $\mathcal D$, are coded by natural numbers through a coding computable in both directions: the code of a TBox is computable from the TBox, and from a number one can compute whether it codes a TBox and, if it does, the TBox. Undecidable means that the predicate "$\mathcal T$ is consistent" on TBoxes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. The source describes $\mathcal{ALCSCC}^{++}$ as the extension of $\mathcal{ALCSCC}$ in which sat-restrictions, which range over all elements of the interpretation, take the place of succ-restrictions, which range over the role successors of an element, and states that consistency in $\mathcal{ALCSCC}^{++}$ is NExpTime-complete, citing F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and query answering in description logics with global and local cardinality constraints*, ECAI 2020 (§6, p. 690). It obtains $\mathcal{ALCSCC}^{++}(\mathcal D)$ by allowing feature roles in sat-restrictions; its example is the concept $\mathrm{sat}(\top = (\mathit{age} \geq \mathit{next}\ \mathit{age}))$, which it explains as describing the individuals that are at least as old as every individual. It defines the semantics of both logics over finite interpretations only (p. 690). The thesis states the theorem as Theorem 9.23 (p. 128). The page takes the infiniteness of $\mathcal D$ in Theorem 5 (p. 691) to mean that its domain set is infinite, as §6 assumes from its start (p. 689). The page adds the assignment of feature roles in sat-restrictions, $\gamma \mapsto \gamma^{\mathcal I}(d)$, which the source gives only through this example; the requirement that the values $c_i$ be defined, which the source's definition of $\gamma^{\mathcal I}$ for partial feature functions leaves implicit (§3, p. 681); and countably infinite sets of names and the coding, where the source allows sets of names that are at most countable (pp. 680–681). The page reads the concepts of $\mathcal{ALCSCC}^{++}(\mathcal D)$ as those of $\mathcal{ALCSCC}^{++}$ with feature roles allowed as set variables of sat-restrictions, following the thesis, which describes $\mathcal{ALCSCC}^{++}$ as $\mathcal{ALCSCC}$ with its succ-restrictions replaced by sat-restrictions (§4.1, p. 44); the source does not list these concepts, and the page leaves out the nominals and CD-restrictions of $\mathcal{ALCOSCC}(\mathcal D)$ (pp. 680–681).

## Depends on

- [The description logic ALCSCC](the-description-logic-alcscc.md)
- [The description logic ALCSCC++ with global and local cardinality constraints](alcscc-with-global-and-local-cardinality.md)
- [Quantifier-free formulas](../../../first-order-logic/automated-deduction/is-quantifier-free.md)
- [Set terms](set-term.md)
- [Presburger terms](integer-term.md)
- [Atomic QFBAPA constraints](constraint.md)
- [Evaluation of set terms](eval.md)
- [Evaluation of Presburger terms](eval-2.md)
- [Satisfaction of atomic QFBAPA constraints](holds.md)
- [Finite Interpretation](finite-interpretation.md)
- [Role successors](successors.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two sat-equivalences force a role to be the product of two concept extensions](role-forced-to-product-of-concept-extensions.md)
- [Counting a finite Cartesian product](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-a-finite-cartesian-product/counting-a-finite-cartesian-product.md)
- [Indexing a finite type by its cardinal](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/indexing-a-finite-type-by-its-cardinal/indexing-a-finite-type-by-its-cardinal.md)
- [The simpler Hilbert's tenth problem SHTP](../../../first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem.md)
- [Every polynomial equation reduces to an input of SHTP with the same solvability over ℕ](../../../first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/polynomial-equations-reduce-to-shtp.md)
- [The simpler Hilbert's tenth problem SHTP is undecidable](../../../first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The remaining prerequisites concern feature roles and finite systems of equations over $\mathbb N = \{0,1,\ldots\}$:

- For feature names $f$ and $g$, the set term $(f = \mathit{next}\,g)$ that the source builds from $\varphi_=$ (thesis, p. 126), and a set term for its converse. In every finite interpretation $\mathcal I$, the first term evaluated at $d \in \Delta^{\mathcal I}$ contains $e \in \Delta^{\mathcal I}$ if and only if the second evaluated at $e$ contains $d$, even for partial features. When $f^{\mathcal I}(d)$ and $g^{\mathcal I}(e)$ are both defined, membership is equivalent to equality of these values.
- For concept names $A_x,A_y,A_z$, a finite set of inclusions with fresh auxiliary roles and features such that a finite interpretation of the concept names extends on the same domain to a model exactly when $|A_x^{\mathcal I}| = |A_y^{\mathcal I}|\cdot|A_z^{\mathcal I}|$, including when either factor is zero.
- A computable map from finite systems of equations $x = n$, $x = y + z$ or $x = y \cdot z$, with variables $x,y,z$ and constants $n \in \mathbb N$, to $\mathcal{ALCSCC}^{++}(\mathcal D)$ TBoxes that are consistent if and only if the systems have solutions over $\mathbb N$.

The lead is the construction of §9.4 of the thesis (pp. 126–128), which is Appendix C.1 of the extended version (pp. 27–28).

## Sources

- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics", in *Automated Deduction – CADE 30*, Lecture Notes in Artificial Intelligence 15943, Springer, 2025, pp. 676–695, <https://doi.org/10.1007/978-3-031-99984-0_35> (open access, CC BY 4.0): §6, the opening paragraph, p. 689, the paragraph "Local and Global Cardinality Constraints" and Theorem 5, pp. 690–691; §2, pp. 678–680 (concrete domains, JD, QFBAPA); §3, pp. 680–682 (ALCSCC, feature roles, TBoxes, models and consistency).
- F. De Bortoli, *Complexity and Expressive Power of Description Logics with Numerical Constraints*, doctoral thesis, Technische Universität Dresden, 2025 (submitted 8 May 2025, defended 11 August 2025), <https://nbn-resolving.org/urn:nbn:de:bsz:14-qucosa2-989517>, read in the PDF published on Qucosa under CC BY 4.0, with its printed page numbers: §9.4, pp. 126–128, Theorem 9.23, p. 128, the same statement; §4.1, p. 44 ($\mathcal{ALCSCC}^{++}$).
- The extended version of the first source, arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>, an unrefereed preprint: Theorem 5, p. 15, and Appendix C.1, pp. 27–28 (Lemma 11, Theorem 7 and Corollary 1, the same statement as Theorem 5).
