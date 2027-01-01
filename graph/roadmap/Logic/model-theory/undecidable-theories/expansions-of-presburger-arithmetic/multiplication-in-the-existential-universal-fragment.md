# Multiplication in the existential–universal fragment of Presburger arithmetic with divisibility

**Lemma (Bozga and Iosif, as given by Pérez and Raha, Appendix B of the arXiv version).** Work in $\langle\mathbb Z,0,1,+,<,\mid\rangle$, where $a\mid b$ holds when $b=ac$ for some integer $c$, and use linear polynomials with integer coefficients as terms. Call a formula with free variables $\vec t$ *existential–universal with right-only universal variables* if it has the form

$$
\exists\vec u\,\forall\vec v\;\psi(\vec t,\vec u,\vec v),
$$

with $\psi$ quantifier-free, in which every divisibility atom has the form $f(\vec t,\vec u)\mid g(\vec t,\vec u,\vec v)$: the universally quantified variables do not occur on the left of a divisibility. Then:

1. For all integers $a$, $b$ and $m$, the formula $\forall m'\,\bigl((a\mid m'\wedge b\mid m')\leftrightarrow m\mid m'\bigr)$, written $\mathrm{lcm}(a,b,m)$, holds exactly when $m$ is a common multiple of $a$ and $b$ that divides every common multiple of $a$ and $b$. It holds exactly when $\mathrm{lcm}(a,b,-m)$ does, so it does not fix the sign of $m$.
2. The perfect-square relation $\{(x,y)\in\mathbb Z^2 : x > 0 \text{ and } y=x^2\}$ is defined by a formula of this form, through the least common multiple of $x$ and $x+1$.
3. The graph $\{(x,y,z)\in\mathbb Z^3:z=xy\}$ of multiplication is defined by a formula of this form with free variables $x$, $y$, $z$, through the identity $4xy=(x+y)^2-(x-y)^2$.

## Depends on

- [Quantifier elimination for Presburger arithmetic](../../../first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md): the divisibility-free part of the language.
- [A set presented by a formula with named parameters](../../../model-theory/first-order-structures-and-their-theories/definability-with-parameters/a-set-presented-by-a-formula-with-named-paramete.md): a relation defined by a formula.

## Proof depends on

- [Divisibility of a product through the gcd](../../../../NumberTheory/primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/int-dvd-mul-iff-div-gcd-dvd.md): for the least common multiple of $x$ and $x+1$.
- [Prenex transformation preserves equivalence](../../../first-order-logic/automated-deduction/prenex-transformation-preserves-equivalence.md): for bringing the formulas of items 2 and 3 to the existential–universal form.

## Expansion

A good expansion adds a page for the least common multiple of two consecutive positive integers and a page defining the square of every integer from the squares of positive integers, each settled by a source or by its own reviewed proof.

## Sources

- G. A. Pérez and R. Raha, "Revisiting parameter synthesis for one-counter automata", in *30th EACSL Annual Conference on Computer Science Logic (CSL 2022)*, Leibniz International Proceedings in Informatics 216, pp. 33:1–33:18, 2022, doi:[10.4230/LIPIcs.CSL.2022.33](https://doi.org/10.4230/LIPIcs.CSL.2022.33) (not read; unverified); read in arXiv:2005.01071v6 ([arXiv](https://arxiv.org/abs/2005.01071v6)), whose numbering is used: Section 2, p. 4, for the structure and its formulas; Section 2.2, p. 5, where the main text names the method (the least common multiple, then squaring, then multiplication) and attributes it to Bozga and Iosif; Appendix B of the arXiv version, proof of Proposition 3, p. 19, with footnote 4 on the sign of $m$, supplies the base construction, and the proof is derived here.
