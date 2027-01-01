# Lechner's translation into the positive-divisibility fragment

**Lemma (Lechner, as given by Pérez and Raha, Proposition 1).** Work in $\langle\mathbb Z,0,1,+,<,\mid\rangle$, where $a\mid b$ holds when $b=ac$ for some integer $c$. Quantifier-free formulas are Boolean combinations of atoms $f < g$ and $f \mid g$, where $f$ and $g$ are linear polynomials with integer coefficients. Let $\forall\exists_R\mathrm{PAD}$ be the set of sentences

$$
\forall x_1\cdots\forall x_n\,\exists y_1\cdots\exists y_m\;\varphi(\vec x,\vec y)
$$

with $\varphi$ quantifier-free, in which every divisibility atom has the form $f(\vec x)\mid g(\vec x,\vec y)$. Let $\forall\exists_R\mathrm{PAD}^+$ consist of those sentences of this form whose matrix $\varphi$ is built with $\wedge$ and $\vee$ from divisibility atoms, order atoms and negated order atoms. Code sentences by natural numbers through a fixed coding computable in both directions. Then some [multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) computes, from the code of every $\forall\exists_R\mathrm{PAD}$ sentence, the code of a $\forall\exists_R\mathrm{PAD}^+$ sentence that is true exactly when the given one is. So the truth of $\forall\exists_R\mathrm{PAD}$ sentences is [many-one reducible](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the truth of $\forall\exists_R\mathrm{PAD}^+$ sentences.

## Remarks

The source's claims beyond the statement above.

- The translation uses an identity for negated divisibilities, valid for all integers $a$ and $b$ (Appendix A of the arXiv version, proof of Proposition 1, p. 19):

$$
a\nmid b \iff (a = 0 \wedge b \ne 0) \vee \exists x'\,\exists x''\,\Bigl(a \mid x' \wedge \bigl((b = x' + x'' \wedge 0 < x'' < a) \vee (b = -x' - x'' \wedge 0 < x'' < -a)\bigr)\Bigr).
$$

## Depends on

- [Quantifier elimination for Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md): the divisibility-free part of the language.
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md): truth of a sentence in the structure.
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md): the machine model.
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): many-one reducibility.

## Proof depends on

- [Prenex transformation preserves equivalence](../../../first-order-logic/automated-deduction/prenex-transformation-preserves-equivalence.md): for moving the new existential quantifiers into the prefix.

## Expansion

A good expansion adds a page for the negation normal form of quantifier-free formulas and a page for the identity for negated divisibilities above, each settled by a source or by its own reviewed proof.

## Sources

- G. A. Pérez and R. Raha, "Revisiting parameter synthesis for one-counter automata", in *30th EACSL Annual Conference on Computer Science Logic (CSL 2022)*, Leibniz International Proceedings in Informatics 216, pp. 33:1–33:18, 2022, doi:[10.4230/LIPIcs.CSL.2022.33](https://doi.org/10.4230/LIPIcs.CSL.2022.33) (not read; unverified); read in arXiv:2005.01071v6 ([arXiv](https://arxiv.org/abs/2005.01071v6)), whose numbering is used: Section 2, p. 4, for the structure and its formulas; Section 2.1, the definitions of $\forall\exists_R\mathrm{PAD}$ and $\forall\exists_R\mathrm{PAD}^+$ and the statement of Proposition 1, p. 4, which the main text attributes to Lechner without a proof; Appendix A of the arXiv version, p. 19, supplies the base construction, and the proof is derived here.
