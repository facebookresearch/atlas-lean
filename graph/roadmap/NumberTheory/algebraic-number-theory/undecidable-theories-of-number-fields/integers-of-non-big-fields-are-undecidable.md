# Rings of integers of non-big algebraic fields have undecidable first-order theory

Call a field of algebraic numbers big when, for every $n$, it contains a number field whose degree is divisible by $n$. One formula of the shape $\forall\forall\exists\cdots\exists$ defines $\mathbb{Z}$ in the ring of integers of every non-big field of algebraic numbers, so all these rings have undecidable first-order theory.

A *field of algebraic numbers* is a subfield $K$ of a fixed algebraic closure $\overline{\mathbb{Q}}$, possibly of infinite degree over $\mathbb{Q}$. It is *big* if

$$
[K : \mathbb{Q}] = \prod_{p \text{ prime}} p^{\infty},
$$

equivalently, if for every positive integer $n$ the field $K$ contains a number field $F$ with $n \mid [F : \mathbb{Q}]$. Let $\mathcal{O}_K$ be the integral closure of $\mathbb{Z}$ in $K$. Following the source, $\mathbb{Z}$ has a *uniform first-order definition* over the rings of integers of a class of fields when there are finitely many polynomials $P_1, \dots, P_\ell \in \mathbb{Z}[t, x_1, \dots, x_r]$ and quantifiers $E_1, \dots, E_r \in \{\forall, \exists\}$ such that, for every field $L$ of the class, an element $t \in \mathcal{O}_L$ satisfies $E_1 x_1 \cdots E_r x_r \bigwedge_{i=1}^{\ell} P_i(t, \bar x) = 0$ in $\mathcal{O}_L$ exactly when $t \in \mathbb{Z}$.

**Theorem (Mazur–Rubin–Shlapentokh).** Let $\mathcal{A}$ be the collection of all non-big fields of algebraic numbers. There is a uniform first-order definition of $\mathbb{Z}$, with quantifier prefix of the form $\forall \forall \exists \cdots \exists$, over the rings of integers $\mathcal{O}_K$ of all fields $K \in \mathcal{A}$. In particular, for every non-big field $K$ of algebraic numbers, the first-order theory of $\mathcal{O}_K$ is undecidable.

The form of the definition is the one the source uses for definitions ((1.5) and Definition 1.6), through which Theorem 4.8 is stated; the explicit formula it displays (Definition 4.9 and Remark 4.16) also contains inequations and disjunctions.

Conventions: every number field is non-big, so the theorem contains a uniform version of Julia Robinson's theorem for rings of integers of number fields.

## Depends on

- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The first-order theory of the integers is undecidable](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/first-order-theory-of-the-integers-is-undecidable.md)
- [The congruence set associated to a multiplicative monoid](monoid-unit-congruence-set.md)
- [Multiplying congruence witnesses adds their coefficients](products-add-congruence-coefficients.md)
- [A unit subgroup gives a congruence subring](unit-subgroup-congruence-subring.md)
- [The field norm descends a unit congruence](unit-congruence-descends-by-norm.md)

## Expansion

For $n\ge 1$, the polynomial $1+X+\cdots+X^{n-1}$ is congruent to $n$ modulo $X-1$. Thus positive powers of a unit $\varepsilon$ witness integer coefficients modulo $(\varepsilon-1)^2$, the idea behind the Pell-equation methods of Robinson, Davis, Denef and Lipshitz (Section 1.6). The Section 2 pages give the congruence construction, the product rule for witnesses, and subring closure when the monoid is a group of units. In this subgroup case, substituting a first-order definition of the subgroup into the congruence condition defines the subring. The norm lemma supplies the descent step used in the non-big-field computation.

The computation itself still needs the bounded-prime step: for a non-big field $K$, some prime $p$ has bounded exponent in the degrees $[F:\mathbb{Q}]$ as $F$ ranges over the number fields inside $K$ (Definition 3.8 and Remark 3.9). The finite-field-of-definition obstruction and its use with norm descent (Lemmas 3.7 and 3.10) lead to the dichotomy that $R_K$ is either $\mathbb{Z}$ or an order, meaning a subring of finite additive index in the ring of integers, in an imaginary quadratic subfield of $K$ (Theorem 3.11).

Section 4 must then eliminate the imaginary quadratic alternative by means of the auxiliary system in Lemma 4.1 and justify the uniform definition in Definition 4.9 and Theorem 4.8, including the conversion from quantification over nonidentity units to two universal ring quantifiers in Remark 4.16. In particular, the displayed equations (4.2)–(4.5) by themselves allow both units to equal $1$ and do not justify the exclusion of noninteger inputs.

The existing undecidability result for $\mathbb{Z}$ supplies the input to the sentence-translation argument: relativizing quantifiers to a definition of $\mathbb{Z}$ transfers undecidability to $\mathcal{O}_K$. A separate transfer applies when $\mathcal{O}_K$ is first-order definable in $K$; it needs that definability hypothesis, not just non-bigness. The [constructible-numbers theorem](constructible-numbers-field-is-undecidable.md) records the application of this latter transfer in Corollaries 1.10 and 1.11.

## Sources

- Barry Mazur, Karl Rubin and Alexandra Shlapentokh, *Defining $\mathbb{Z}$ using unit groups*, Acta Arith. 214 (2024), 235–255, https://doi.org/10.4064/aa230505-6-6; Theorem 4.8, stated in Section 1.5 and proved in Section 4 of arXiv:2303.02521v3, with Definition 1.8 (big fields).
