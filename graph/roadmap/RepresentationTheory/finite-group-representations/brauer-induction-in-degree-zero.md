# Brauer induction in degree zero

Let $G$ be a finite group and $F$ a field of characteristic zero. Suppose $x^d=1$ has $d$
distinct solutions in $F$ whenever $d$ is the order of an element of $G$. For $H\le G$, write
$R_F(H)$ for the group of formal differences of isomorphism classes of finite-dimensional
$F$-representations of $H$ under direct sum. Degree is the homomorphism to $\mathbb Z$ taking
$[U]$ to $\dim_F U$. Extend induction $U\mapsto F[G]\otimes_{F[H]}U$ additively to
$\operatorname{Ind}_H^G:R_F(H)\to R_F(G)$.

For a homomorphism $\chi:H\to F^\times$, write $F_\chi$ for the line with action by $\chi$
and $F_{1_H}$ for the line with trivial action. Then

$$
\ker\bigl(\deg:R_F(G)\to\mathbb Z\bigr)
=\sum_{(H,\chi)}\mathbb Z\,\operatorname{Ind}_H^G\bigl([F_\chi]-[F_{1_H}]\bigr).
$$

The sum ranges over **elementary** subgroups $H\le G$ and all homomorphisms $\chi:H\to F^\times$.
It consists of finite integral combinations, including the empty sum. The two lines in each
difference belong to the same subgroup. For the trivial group both sides are zero.

## Depends on

- [Elementary groups in Brauer induction](elementary-groups.md)
- [Order of a group element](../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Roots of unity](../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/roots-of-unity-in-commutative-monoids/the-subgroup-cut-out-by-a-power-equation.md)
- [Group algebra of a finite group](../representations-of-groups/modular-representations-of-finite-groups/group-algebra-of-a-finite-group.md)
- [Group completion](../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/the-grothendieck-group-of-a-commutative-monoid/the-group-completion-by-formal-fractions.md), for formal differences
- [The one-dimensional representation of a character](../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md)
- [Finite-dimensional vector space](../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) and [cardinality of a basis](../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md), for degree
- [Induction of scalars](../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md) and [balanced tensor product](../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balanced.md), for induction along $F[H]\to F[G]$

## Proof depends on

- [Brauer induction from elementary subgroups](brauer-induction-from-elementary-subgroups.md), applied to the trivial line
- [Restriction](../representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/restriction-to-a-subgroup.md), both along inclusions and along quotient maps for inflation
- [Schur's lemma](schur-s-lemma-and-multiplicities/schur-lemma.md) and [the character pairing](../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-inner-product-is-the-dimension-of-intertwiners.md), to lift character identities to virtual classes
- [Character of a tensor product](characters-of-representations/char-tensor.md) and [projection formula](induced-characters-and-brauer-induction/induced-mul-of-conj-invariant.md), to carry the degree-zero factor inside induction
- [Character and dimension of an induced representation](../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/finrank-ind-and-character.md) and [transitivity of induction](induced-characters-and-brauer-induction/induced-induced.md)
- [Maschke averaging](maschke-averaging.md) and [induction from a homogeneous component](../representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/clifford-induction-from-a-component.md), for the decomposition through irreducibles of elementary groups
- [Centre of a group](../../GroupTheory/group-basics/group-center.md) and [minimal polynomial criterion for an eigenbasis](../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/exists-eigenbasis-iff-minpoly-eq-prod-x.md), for the scalar action of the centre on an irreducible
- [Function model of induction](../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md), [equivalence with the tensor model](../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/ind-equiv-coind.md) and [coset coordinates](../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/coind-equiv.md), for the permutation summands
- [Nontrivial centre of a nontrivial finite $p$-group](../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-nontrivial-finite-p-group-has-nontrivial-center.md) and [Lagrange's theorem](../../GroupTheory/group-basics/lagrange-theorem.md), for the decrease in group order
- [Chinese remainder theorem](../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md) and [internal direct products](../../GroupTheory/group-basics/products-and-standard-examples/internal-direct-product-criterion.md), for closure of elementary groups under subgroups and quotients
- [Orders under homomorphisms](../../GroupTheory/orders-and-spectra/element-orders/order-of-the-image-of-an-element-divides-its-order.md), for the roots of unity needed in the quotient
- [Subgroups of a quotient](../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md) and [the coset action on an induced module](../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/coind-blocks.md), to pull induced differences back through the central quotient

## Expansion

The main steps to separate are the reduction to elementary groups by the projection formula,
the choice of inducing lines for irreducibles with the centre in their inducing subgroups,
and the compatibility of inflation with induction through the central quotient.

## Sources

The degree-zero identity under the stated roots-of-unity hypothesis is **derived here**.
The following inherited credits concern only the conventions for elementary subgroups,
induced classes and degree-zero differences. Neither the field hypothesis nor the identity
rests on these credits.

- K. Česnavičius, [*Local factors valued in normal domains*](https://webusers.imj-prg.fr/~kestutis.cesnavicius/epsilon-schemes.pdf), author's version of 15 October 2014, §5.2 and Proposition 5.3(b) with proof (not read; unverified). Indirect attribution via this reference only: P. Deligne, 1973, §1.5 (not read; unverified).
- Via Česnavičius: J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer, 1977, §12.3, proof of Theorem 24, and §12.6, Theorem 27 (not read; unverified).
