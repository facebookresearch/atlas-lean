# Lechner's translation removes negated divisibilities from one-alternation Presburger arithmetic with divisibility

Every sentence of the one-alternation fragment of Presburger arithmetic with divisibility in which existential variables stay on the right of divisibilities can be computably turned into an equivalent sentence of the same form with no negated divisibility.

**Fragments.** *Presburger arithmetic with divisibility* (PAD) is the first-order theory of $\langle\mathbb Z,0,1,+,<,\mid\rangle$, where $a\mid b$ holds when $b=ac$ for some $c\in\mathbb Z$ (see [Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md) for the divisibility-free part). Quantifier-free PAD formulas are Boolean combinations of atoms $f(\vec x)<g(\vec x)$ and $f(\vec x)\mid g(\vec x)$ with linear polynomials $f$, $g$ with integer coefficients. The fragment $\forall\exists_R\mathrm{PAD}$ consists of the sentences

$$
\forall x_1\cdots\forall x_n\,\exists y_1\cdots\exists y_m\;\varphi(\vec x,\vec y),
$$

with $\varphi$ quantifier-free, in which every divisibility atom has the form $f(\vec x)\mid g(\vec x,\vec y)$; that is, the existentially quantified variables do not occur on the left of a divisibility. The *positive* fragment $\forall\exists_R\mathrm{PAD}^+$ further requires $\varphi$ to be built with $\wedge$ and $\vee$ from divisibility atoms, order atoms and negated order atoms.

**Proposition (Lechner).** For every $\forall\exists_R\mathrm{PAD}$ sentence $\varphi_1$ one can compute a $\forall\exists_R\mathrm{PAD}^+$ sentence $\varphi_2$ such that $\varphi_1$ is true if and only if $\varphi_2$ is true.

## Depends on

- [Quantifier elimination for Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source states the translation as "Lechner's trick" and refers to Lechner's paper for it. A good expansion records the translation and its correctness proof.

## Sources

- G. A. Pérez and R. Raha, "Revisiting parameter synthesis for one-counter automata", in *30th EACSL Annual Conference on Computer Science Logic (CSL 2022)*, Leibniz International Proceedings in Informatics 216, pp. 33:1–33:18, 2022, doi:[10.4230/LIPIcs.CSL.2022.33](https://doi.org/10.4230/LIPIcs.CSL.2022.33); read in arXiv:2005.01071v6 ([arXiv](https://arxiv.org/abs/2005.01071v6)), whose numbering is used: Section 2, the definitions of PAD, $\forall\exists_R\mathrm{PAD}$ and $\forall\exists_R\mathrm{PAD}^+$, and Proposition 1.
- A. Lechner, "Synthesis problems for one-counter automata", in *Reachability Problems (RP 2015)*, as cited by the first source for this proposition.
