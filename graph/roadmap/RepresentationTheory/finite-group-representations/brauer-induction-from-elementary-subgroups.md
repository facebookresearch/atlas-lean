# Brauer induction from elementary subgroups

Let $G$ be a finite group and $F$ a field of characteristic zero. Assume that for every
$g\in G$ of order $d$, the equation $x^d=1$ has $d$ distinct solutions in $F$.
For example, $F=\mathbb C$ satisfies this condition.

Write $R_F(G)$ for the group of virtual representations: it has one generator $[V]$ per
isomorphism class of finite-dimensional $F$-representations of $G$, with relations
$[V\oplus W]=[V]+[W]$ in this abelian group. For $H\le G$ and a homomorphism
$\chi:H\to F^\times$, let $F_\chi$ be the line on which $h\in H$ acts by $\chi(h)$.
Induction takes an $F[H]$-module $U$ to $F[G]\otimes_{F[H]}U$ with $G$ acting on the left factor.

Every $v\in R_F(G)$ has an expression

$$
v=\sum_{i=1}^{r} n_i\,[\operatorname{Ind}_{H_i}^{G} F_{\chi_i}],
$$

where $r\ge 0$ is an integer, $n_i\in\mathbb Z$, each $H_i\le G$ is elementary and
$\chi_i:H_i\to F^\times$ is a homomorphism. The prime witnessing elementarity may vary with
$i$, and the empty sum represents zero.

For the kernel of the degree map see [Brauer induction in degree zero](brauer-induction-in-degree-zero.md).

## Depends on

- [Elementary groups in Brauer induction](elementary-groups.md)
- [Order of a group element](../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Roots of unity](../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/roots-of-unity-in-commutative-monoids/the-subgroup-cut-out-by-a-power-equation.md)
- [Group algebra of a finite group](../representations-of-groups/modular-representations-of-finite-groups/group-algebra-of-a-finite-group.md)
- [Group completion](../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/the-grothendieck-group-of-a-commutative-monoid/the-group-completion-by-formal-fractions.md), applied to isomorphism classes under direct sum
- [The one-dimensional representation of a character](../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md)
- [Finite-dimensional vector space](../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Induction of scalars](../../Algebra/categories-of-algebraic-structures/modules/induction-and-restriction-of-scalars/induce-scalars.md) and [balanced tensor product](../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/balanced-tensor-products-over-a-possibly-noncomm/balanced.md), for induction along $F[H]\to F[G]$

## Proof depends on

- [Maschke averaging](maschke-averaging.md), to split off irreducible summands
- [Schur's lemma](schur-s-lemma-and-multiplicities/schur-lemma.md) and [the character pairing](../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-inner-product-is-the-dimension-of-intertwiners.md), to detect equality of virtual classes
- [Minimal polynomial criterion for an eigenbasis](../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/exists-eigenbasis-iff-minpoly-eq-prod-x.md), for actions of finite order
- [Chinese remainder theorem](../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md) and [Lagrange's theorem](../../GroupTheory/group-basics/lagrange-theorem.md), to separate the two factors in subgroups of elementary groups
- [Nontrivial centre of a nontrivial finite $p$-group](../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-nontrivial-finite-p-group-has-nontrivial-center.md), applied to the quotient by the centre in the nonabelian case
- [Induction from a homogeneous component](../representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/clifford-induction-from-a-component.md), to reduce an irreducible representation of an elementary group to induction from a line
- [Subgroups of a quotient](../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md) and [orders under homomorphisms](../../GroupTheory/orders-and-spectra/element-orders/order-of-the-image-of-an-element-divides-its-order.md), for passing to and from the faithful quotient
- [Recognition of an internal direct product](../../GroupTheory/group-basics/products-and-standard-examples/internal-direct-product-criterion.md), for the factors in quotients and centralizers
- [Restriction of representations](../representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/restriction-to-a-subgroup.md), along inclusions and quotient maps
- [Character of an induced representation](../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/finrank-ind-and-character.md), including the coset formula
- [Character of a tensor product](characters-of-representations/char-tensor.md), [projection formula](induced-characters-and-brauer-induction/induced-mul-of-conj-invariant.md) and [induction in stages](induced-characters-and-brauer-induction/induced-induced.md), for stability of the span under multiplication by virtual classes
- [Integral elements form a subalgebra](../../RingTheory/integral-extensions/algebraic-integers-ring.md), for the ring containing the character values
- [Maximal ideals over proper ideals](../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md), [lying over](../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/lying-over.md) and [maximality in integral extensions](../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/maximality-in-integral-extensions.md), to test the ideal after reduction to a residue field
- [Prime ideals of a product](../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/ideals-and-spectra-of-products/prime-ideals-of-a-product.md), to select an evaluation point
- [Centralizer](../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) and [Sylow existence](../../GroupTheory/sylow-and-hall-subgroups/sylow-existence.md), for the elementary subgroup at that point

## Expansion

A breakdown should distinguish induction of irreducibles of elementary groups from lines,
closure of the proposed span under tensoring, and detection of the unit in that span by
reduction modulo maximal ideals. The last step needs a choice of elementary subgroup in
the centralizer of an element of order prime to the residue characteristic.

## Sources

The integral spanning statement under the stated roots-of-unity hypothesis is **derived here**.
The following credits concern only the conventions for elementary groups, virtual classes
and induction. They are not used to justify the hypothesis on $F$ or the spanning statement.

- K. Česnavičius, [*Local factors valued in normal domains*](https://webusers.imj-prg.fr/~kestutis.cesnavicius/epsilon-schemes.pdf), author's version of 15 October 2014, §5.2 and Proposition 5.3(a) with proof (not read; unverified). Indirect attribution via this reference only: P. Deligne, 1973, §1.5 (not read; unverified).
- Via Česnavičius: J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer, 1977, §12.6, Theorem 27, and §12.3, proof of Theorem 24 (not read; unverified).
