# Truth of ∀∃_R sentences of Presburger arithmetic with divisibility is undecidable

Truth of sentences $\forall \vec x\, \exists \vec y\, \varphi$ of Presburger arithmetic with divisibility over the integers, with the existential variables only on the right of divisibilities, is undecidable.

**Fragments.** *Presburger arithmetic with divisibility* (PAD) is the first-order theory of $\langle\mathbb Z,0,1,+,<,\mid\rangle$, where $a\mid b$ holds when $b=ac$ for some $c\in\mathbb Z$ (see [Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md) for the divisibility-free part). Quantifier-free PAD formulas are Boolean combinations of atoms $f(\vec x)<g(\vec x)$ and $f(\vec x)\mid g(\vec x)$ with linear polynomials $f$, $g$ with integer coefficients. The fragment $\forall\exists_R\mathrm{PAD}$ consists of the sentences

$$
\forall x_1\cdots\forall x_n\,\exists y_1\cdots\exists y_m\;\varphi(\vec x,\vec y),
$$

with $\varphi$ quantifier-free, in which every divisibility atom has the form $f(\vec x)\mid g(\vec x,\vec y)$; that is, the existentially quantified variables do not occur on the left of a divisibility. The *positive* fragment $\forall\exists_R\mathrm{PAD}^+$ further requires $\varphi$ to be built with $\wedge$ and $\vee$ from divisibility atoms, order atoms and negated order atoms.

**Proposition (Bozga and Iosif).** Truth of $\forall\exists_R\mathrm{PAD}$ sentences is undecidable.

## Depends on

- [Quantifier elimination for Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

The proof shows that the complementary language is undecidable by defining in it the least-common-multiple predicate, then the squaring predicate and then integer multiplication, so that solvability of Diophantine equations reduces to it and the DPRM theorem applies. A good expansion adds pages for these three definitions, carried out in Appendix B of arXiv:2005.01071v6.

## Sources

- G. A. Pérez and R. Raha, "Revisiting parameter synthesis for one-counter automata", in *30th EACSL Annual Conference on Computer Science Logic (CSL 2022)*, Leibniz International Proceedings in Informatics 216, pp. 33:1–33:18, 2022, doi:[10.4230/LIPIcs.CSL.2022.33](https://doi.org/10.4230/LIPIcs.CSL.2022.33); read in arXiv:2005.01071v6 ([arXiv](https://arxiv.org/abs/2005.01071v6)), whose numbering is used: Section 2.2, the paragraph before Proposition 3 and Proposition 3.
- M. Bozga and R. Iosif, "On decidability within the arithmetic of addition and divisibility", in *Foundations of Software Science and Computational Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 425–439, 2005, doi:[10.1007/978-3-540-31982-5_27](https://doi.org/10.1007/978-3-540-31982-5_27), cited by the source for the undecidability of $\forall\exists_R\mathrm{PAD}$.
