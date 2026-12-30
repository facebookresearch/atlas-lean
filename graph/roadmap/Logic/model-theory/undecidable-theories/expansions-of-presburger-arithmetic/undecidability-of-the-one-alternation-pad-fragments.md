# The one-alternation fragment of Presburger arithmetic with divisibility is undecidable

The truth of sentences ∀x⃗ ∃y⃗ φ in Presburger arithmetic with divisibility over the integers is undecidable even when the existential variables may not occur on the left of a divisibility, and even when divisibility constraints may not be negated.

**Fragments.** *Presburger arithmetic with divisibility* (PAD) means the first-order theory of $\langle\mathbb Z,0,1,+,<,\mid\rangle$, where $a\mid b$ holds when $b=ac$ for some $c\in\mathbb Z$ (see [Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md) for the divisibility-free part). Quantifier-free PAD formulas are Boolean combinations of atoms $f(\vec x) < g(\vec x)$ and $f(\vec x)\mid g(\vec x)$ with linear polynomials $f$, $g$ with integer coefficients. The fragment $\forall\exists_R\mathrm{PAD}$ consists of the sentences

$$
\forall x_1\cdots\forall x_n\,\exists y_1\cdots\exists y_m\;\varphi(\vec x,\vec y),
$$

with $\varphi$ quantifier-free, in which every divisibility atom has the form $f(\vec x)\mid g(\vec x,\vec y)$; that is, the existentially quantified variables do not occur on the left of a divisibility. The *positive* fragment $\forall\exists_R\mathrm{PAD}^+$ further requires $\varphi$ to be built with $\wedge$ and $\vee$ from divisibility atoms, order atoms and negated order atoms. Sentences are coded by natural numbers through a fixed coding computable in both directions.

**Theorem (Pérez and Raha, Proposition 3 and Theorem 2).** Truth of $\forall\exists_R\mathrm{PAD}$ sentences is undecidable (Proposition 3, credited there to Bozga and Iosif), and so is truth of $\forall\exists_R\mathrm{PAD}^+$ sentences (Theorem 2).

## Remarks

The source's claims beyond the statement above.

- The second statement corrects an earlier claim that the positive fragment is decidable, made by Bozga and Iosif and repeated in Lechner's work; for that reason Lechner's thesis had stated the decidability of parameter synthesis for one-counter automata with parameters only conditionally (abstract, p. 1, and Section 1, p. 3).
- Pérez and Raha add a constraint to a subset of the positive fragment, the Bozga–Iosif–Lechner fragment, and prove that the truth of its sentences is decidable (Section 2.3, Theorem 4, p. 5); a re-encoding of the synthesis problems into it then shows those problems decidable (Section 4, Theorem 10, p. 8, and Corollary 17, p. 12).

## Depends on

- [Quantifier elimination for Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem over the integers is undecidable](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md)
- [Multiplication in the existential–universal fragment of Presburger arithmetic with divisibility](multiplication-in-the-existential-universal-fragment.md): for writing each polynomial equation as a sentence of that form.
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md): for passing to the negations of those sentences.
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): for the two computable translations.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): for both reductions.
- [Lechner's translation into the positive-divisibility fragment](lechner-translation-into-the-positive-fragment.md): for the second statement.

## Sources

- G. A. Pérez and R. Raha, "Revisiting parameter synthesis for one-counter automata", in *30th EACSL Annual Conference on Computer Science Logic (CSL 2022)*, Leibniz International Proceedings in Informatics 216, pp. 33:1–33:18, 2022, doi:[10.4230/LIPIcs.CSL.2022.33](https://doi.org/10.4230/LIPIcs.CSL.2022.33) (not read; unverified); read in arXiv:2005.01071v6 ([arXiv](https://arxiv.org/abs/2005.01071v6)), whose numbering is used: the definitions of PAD, $\forall\exists_R\mathrm{PAD}$ and $\forall\exists_R\mathrm{PAD}^+$ in Section 2, p. 4; Proposition 1 (Lechner's translation) in Section 2.1, p. 4; Theorem 2 and Proposition 3 in Section 2.2, p. 5, with the proof of Proposition 3 in Appendix B of the arXiv version, p. 19; and, for the remarks, the abstract, Section 1, Section 2.3 and Section 4 at the pages given there.
