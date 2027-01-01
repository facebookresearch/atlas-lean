# The field of constructible numbers has undecidable first-order theory

The field of constructible numbers, the smallest subfield of the algebraic numbers closed under taking square roots of positive elements, has an undecidable first-order theory in the language of rings. This answers a question of Tarski from 1948.

Let $\mathbb{K}$ be the *field of constructible numbers*, the [constructible real numbers](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/gauss-wantzel-theorem-on-constructible-polygons/is-constructible.md): the least subfield of $\mathbb R$ in which every positive element has a square root. Work in the language of rings $\{+, \cdot, 0, 1\}$ with equality.

**Theorem (Mazur–Rubin–Shlapentokh).** No algorithm decides which first-order sentences of the language of rings hold in $\mathbb{K}$.

## Remarks

The source's claims beyond the statement above. Mazur, Rubin and Shlapentokh show the same for these fields (Corollary 1.10): [non-big](integers-of-non-big-fields-are-undecidable.md) unions of towers $F_1\subseteq F_2\subseteq\cdots$ that start at a number field and have each $F_{i+1}/F_i$ Galois; non-big Galois extensions over a number field; unions of towers that start at a number field and have each step of degree at most a fixed $d \ge 2$; the field generated over a number field by all its extensions of degree at most $d \ge 2$; and the fields obtained from a number field by adjoining, again and again, $n$-th roots of all elements, or $2n$-th roots of all positive elements.

## Depends on

- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Subfield](../../../Algebra/rings-and-fields/subfield.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Constructible real numbers](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/gauss-wantzel-theorem-on-constructible-polygons/is-constructible.md)

## Proof depends on

- [Rings of integers of non-big algebraic fields have undecidable first-order theory](integers-of-non-big-fields-are-undecidable.md)
- [Definable integers or polynomial rings make the theory of a field hereditarily undecidable](../../../Logic/model-theory/undecidable-theories/theories-of-fields/definable-integers-give-hereditary-undecidability.md), applied with the parameters used to define the ring of integers
- [The first-order theory of the integers is undecidable](../../../Logic/proof-theory/g-del-s-incompleteness-theorems/undecidability-of-the-ring-of-integers/the-ring-of-integers-has-undecidable-theory.md)

## Expansion

A good expansion adds pages for Shlapentokh's bounded and unbounded primes of infinite algebraic extensions of $\mathbb Q$ (her Definition 4.2; Mazur, Rubin and Shlapentokh call such fields uniformly $p$-bounded), for a first-order formula that defines the algebraic integers inside such bounded extensions (her Theorem 5.10, whose definition uses parameters, as she notes on p. 6), and for the fact that $\mathbb K$ is not big and is $q$-bounded for every odd prime $q$.

## Sources

- Barry Mazur, Karl Rubin and Alexandra Shlapentokh, *Defining $\mathbb{Z}$ using unit groups*, Acta Arith. 214 (2024), 235–255, https://doi.org/10.4064/aa230505-6-6 (not read; unverified); read in arXiv:2303.02521v3: Corollary 1.11 and its proof, and Corollary 1.10 with its proof, Section 1.5, pp. 4–5.
- Alexandra Shlapentokh, *First-order decidability and definability of integers in infinite algebraic extensions of the rational numbers*, Israel J. Math. 226 (2018), no. 2, 579–633, https://doi.org/10.1007/s11856-018-1708-y (not read; unverified); read in arXiv:1307.0743v3, whose numbering is used: Notation 4.1, Definition 4.2 and Theorem 5.10, pp. 16–28, and the remark on parameters, p. 6, cited by Mazur, Rubin and Shlapentokh for the definability step.
