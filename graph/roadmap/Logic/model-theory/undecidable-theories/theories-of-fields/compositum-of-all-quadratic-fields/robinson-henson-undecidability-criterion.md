# Rings of algebraic integers with definable families of arbitrarily large finite sets interpret Robinson's Q

Fix an algebraic closure $\mathbb{Q}^{\mathrm{alg}}$ of $\mathbb{Q}$, let $F \subseteq \mathbb{Q}^{\mathrm{alg}}$ be a field of algebraic numbers, and let $R = \mathcal{O}_F$ be the ring of algebraic integers in $F$ (the integral closure of $\mathbb{Z}$ in $F$). Let $\mathcal{F} \subseteq \mathcal{P}(R)$ be a family of subsets of $R$ parametrized by a formula $\varphi(x; y_1, \dots, y_n)$ in the language of rings $\mathcal{L}_{\mathrm{ring}} = \{0, 1; +, \cdot\}$, meaning that for every $S \subseteq R$,

$$
S \in \mathcal{F} \iff \exists b_1, \dots, b_n \in R\; \forall x \in R\; \bigl(x \in S \leftrightarrow R \models \varphi(x; b_1, \dots, b_n)\bigr).
$$

If $\mathcal{F}$ contains sets of arbitrarily large finite cardinality, then the complete first-order theory $\mathrm{Th}(R)$ interprets [Robinson's arithmetic $Q$](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md), and hence $\mathrm{Th}(R)$ is undecidable.

## Depends on

- [Robinson's arithmetic Q](../../../../first-order-logic/peano-arithmetic-and-robinson-s-q/qtheory.md)
- [Complete theory of a first-order structure](../../../../first-order-logic/theory-of-structure.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Every field has an algebraic closure](../../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Robinson arithmetic Q is essentially undecidable](../../essentially-undecidable-theories/robinson-arithmetic-q-is-essentially-undecidable.md)
- [Essential undecidability characterized by interpretation](../../essentially-undecidable-theories/essential-undecidability-characterized-by-interp.md)
- [Theories interpreting an essentially undecidable theory are essentially undecidable](../../essentially-undecidable-theories/theories-interpreting-an-essentially-undecidable.md)
- [Disjunctions of essentially undecidable theories are essentially undecidable](../../essentially-undecidable-theories/disjunctions-of-essentially-undecidable-theories.md)

## Expansion

Martínez-Ranero, Utreras and Videla (Section 2, Lemma 3, p. 2 of arXiv:1809.04670v1) recall this criterion without proof, attributing it to C. W. Henson via L. van den Dries (1988) as an improvement of J. Robinson (1962) (not read; unverified). In L. van den Dries (*Journal für die reine und angewandte Mathematik* 388 (1988), §3.3, p. 199), the proof is likewise omitted, with an indication that Henson modified J. Robinson's construction (1962, p. 302, which assumed all sets in the family are finite and interpreted $(\mathbb{N}, +, \cdot)$) (not read; unverified) to interpret a model of the weak essentially undecidable theory studied in A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, 1953, pp. 53–60 (not read; unverified). A good expansion breaks down the interpretation proof from J. Robinson (1962) (not read; unverified) and Henson's modification.

## Sources

- C. Martínez-Ranero, J. Utreras and C. R. Videla, *Undecidability of $\mathbb{Q}^{(2)}$*, Proceedings of the American Mathematical Society 148(3):961–964, 2020, <https://doi.org/10.1090/proc/14849> (not read; unverified); locators refer to arXiv:1809.04670v1, <https://arxiv.org/abs/1809.04670v1>: Section 2, Lemma 3, p. 2 (states the interpretation of Robinson's arithmetic $Q$ and undecidability of $\mathrm{Th}(R)$, crediting C. W. Henson via van den Dries and J. Robinson, *On the decision problem for algebraic rings*, Studies in Mathematical Analysis and Related Topics, Stanford Univ. Press, 1962, pp. 297–304 (not read; unverified)). The source writes $\subset$ for non-strict inclusion and $F$ for an element of $\mathcal{F}$; written $\subseteq$ and $S$ here to distinguish a subset from the ambient field $F$.
- L. van den Dries, *Elimination theory for the ring of algebraic integers*, Journal für die reine und angewandte Mathematik 388 (1988), 189–205, <https://gdz.sub.uni-goettingen.de/id/PPN243919689_0388> (published copy read via GDZ, LOG_0014): §3.1, Proposition 3.2 and §3.3, pp. 198–199 (takes $R$ to be the ring of algebraic integers of a field $F \subset \mathbb{C}$ of algebraic numbers, states undecidability of $R$ in Proposition 3.2, and in §3.3 credits C. W. Henson with modifying J. Robinson's 1962 p. 302 construction (not read; unverified) to interpret a model of the weak essentially undecidable theory of A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, 1953, pp. 53–60 (not read; unverified)).
