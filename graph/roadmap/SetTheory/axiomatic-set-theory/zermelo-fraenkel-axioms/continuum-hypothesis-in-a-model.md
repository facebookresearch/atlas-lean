# The continuum hypothesis in a model

Let $M=(D,E)$ be a set-sized model of ZFC in the language of membership. Then $M\models\mathrm{CH}$ if and only if some $b\in D$ is, **according to $M$**, a bijection from its least uncountable ordinal onto its power set of its natural numbers. In particular, the quantified bijection is an element of $D$, equality is equality in the structure, and membership in the defining formula is interpreted by $E$. The model need not be transitive, well-founded, or countable.

For a transitive set model with actual membership, the target of this internal bijection is $\mathcal P(\omega)\cap M$ and the source is $\omega_1^M$. Neither the power set nor the least uncountable ordinal may be replaced by its ambient counterpart without an additional argument.

Proof. Satisfaction of a sentence in an arbitrary structure $(D, E)$ for the language of membership is defined by recursion on the formula: equality is equality in $D$, membership is read as $E$, the connectives are read classically, and an existential quantifier ranges over $D$ (Koepke, Definition 16; in Mathlib, `FirstOrder.Language.Sentence.Realize`, whose existential, relation and equality clauses are `FirstOrder.Language.BoundedFormula.realize_ex`, `FirstOrder.Language.BoundedFormula.realize_rel` and `FirstOrder.Language.BoundedFormula.realize_bdEqual`). CH is the sentence that some set is a bijection from the least uncountable ordinal onto the power set of the natural numbers, with these defined notions expanded into the language of membership. By the existential clause, $M \models \mathrm{CH}$ exactly when some $b \in D$ satisfies in $M$ the formula expressing that $b$ is such a bijection, with membership read as $E$; this is the first paragraph. For a transitive set model $M$ with actual membership, $\omega^M = \omega$ and the power set of $\omega$ in the sense of $M$ is $\mathcal P(\omega) \cap M$ (Miquel, Corollary 1.36 and Proposition 1.38, proved there through the absoluteness of $\Delta_0$ formulas), which gives the second paragraph.

## Depends on

- [CH as a first-order sentence](ch-and-gch-sentences.md)
- [ZFC in the first-order language of membership](zfc-axioms.md)

## Proof depends on

- [CH as a first-order sentence](ch-and-gch-sentences.md): expand the defined symbols and apply the existential and atomic satisfaction clauses to this sentence.
- [Δ₀ formulas are absolute for transitive classes](../transitive-models-and-absoluteness/delta-zero-absoluteness.md): for the transitive case in the second paragraph.

## Sources

- P. Koepke, [*Models of Set Theory I*](https://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf), §4, Definition 16 (satisfaction for arbitrary membership structures) and Lemma 17 (agreement with relativization for the membership structure on a nonempty set); §14 (model-relative power sets and $\omega_1$).
- A. Miquel, [*An Introduction to Forcing*, ch. 1](https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf), Proposition 1.16 (defined symbols), Corollary 1.36 and Proposition 1.38 (natural numbers and power sets of a transitive model).
