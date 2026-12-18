# Essentially hereditarily undecidable theory

Let $L$ be a first-order language with a finite signature, and fix a bijective coding of the sentences of $L$ by natural numbers that is computable in both directions. A *recursively enumerable (RE) theory* $U$ in $L$ is a set of sentences of $L$ whose set of codes is [recognizable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), identified with its deductive closure under classical first-order [provability](../../../../../first-order-logic/first-order-natural-deduction/provable.md). Write $U_{\mathfrak{p}} = \{\ulcorner \varphi \urcorner \mid U \vdash \varphi\}$ for the set of codes of theorems of $U$ and $U_{\mathfrak{r}} = \{\ulcorner \varphi \urcorner \mid U \vdash \neg \varphi\}$ for the set of codes of sentences refuted by $U$. For RE theories $U$ and $V$ in the same language $L$, write $U \subseteq_{\mathsf{e}} V$ (saying that $V$ is an *extension* of $U$ and $U$ is a *subtheory* of $V$) when $U_{\mathfrak{p}} \subseteq V_{\mathfrak{p}}$, and $U =_{\mathsf{e}} V$ when $U_{\mathfrak{p}} = V_{\mathfrak{p}}$. Write $U + W$ for the RE theory axiomatized by the union of the axiom sets of $U$ and $W$ in the same language.

Let $\mathcal{P}$ be a property of RE theories in finite signatures. An RE theory $U$ in $L$ is:

- *essentially $\mathcal{P}$* when every [consistent](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) RE extension $V \supseteq_{\mathsf{e}} U$ in $L$ has property $\mathcal{P}$;
- *hereditarily $\mathcal{P}$* when every consistent RE subtheory $W \subseteq_{\mathsf{e}} U$ in $L$ has property $\mathcal{P}$;
- *potentially $\mathcal{P}$* when some consistent RE extension $V \supseteq_{\mathsf{e}} U$ in $L$ has property $\mathcal{P}$.

A theory $U$ is *decidable* when $U_{\mathfrak{p}}$ is [decidable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise. In particular, $U$ is *hereditarily undecidable* when every consistent RE subtheory of $U$ in $L$ is undecidable, and *essentially hereditarily undecidable* when every consistent RE extension of $U$ in $L$ is hereditarily undecidable.

In the degenerate case where $U$ is inconsistent, $U$ has no consistent RE extensions, so the universal quantification in *essentially $\mathcal{P}$* holds vacuously.

## Remarks

The source's claims beyond the statement above. Visser notes that when $\mathcal{R}$ is a binary relation between theories, the modifiers *essential*, *hereditary* and *potential* apply to the first argument (Section 2.3, p. 537). He credits Tarski, Mostowski and Robinson, *Undecidable Theories* (1953) (not read; unverified), with the terminological rules giving the name *essential hereditary undecidability* and with proving that Robinson arithmetic $\mathsf{Q}$ has the property, and credits Hanf (1965) (not read; unverified) as the earliest paper found using the systematic name (Section 1, footnote 1, p. 530).

## Depends on

- [Provability from a set of formulas](../../../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Consistent set of formulas](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Essentially undecidable theory](../../essentially-undecidable-theory.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 1, footnote 1, p. 530; Section 2.1, p. 530; and Section 2.3, pp. 536–537.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, North-Holland, 1953 (not read; unverified); cited through Visser (2024), Section 1, footnote 1, p. 530.
- W. Hanf, "Model-theoretic methods in the study of elementary logic", in *The Theory of Models*, North-Holland, 1965, pp. 132–145 (not read; unverified); cited through Visser (2024), Section 1, footnote 1, p. 530.
