# Basic structure of finite p-groups

The basic structure of finite $p$-groups: the order criterion, the nontrivial center and its meeting with every nontrivial normal subgroup, normal subgroups of every order dividing the group order, nilpotence, maximal subgroups and their number, the groups of order $p^2$, and the nonabelian groups of order $p^3$ with their center, commutator subgroup, conjugacy classes and, for odd $p$, their classification. The definition of $p$-groups, the fixed-point congruence and the criterion for simplicity of finite $p$-groups are proved in Mathlib and linked below. The Frattini subgroup and Burnside's basis theorem are in the folder on Frattini quotients, and solvability of finite $p$-groups in the folder on their composition series.

- [A finite group is a p-group exactly when its order is a power of p](a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md)
- [A nontrivial finite p-group has nontrivial center](a-nontrivial-finite-p-group-has-nontrivial-center.md)
- [A nontrivial normal subgroup of a finite p-group meets the center nontrivially](a-nontrivial-normal-subgroup-of-a-finite-p-group-meets-the-center-nontrivially.md)
- [A group of order pⁿ has a normal subgroup of order pᵐ for each m ≤ n](a-group-of-order-p-to-the-n-has-a-normal-subgroup-of-order-p-to-the-m-for-each-m-at-most-n.md)
- [A finite p-group is nilpotent](a-finite-p-group-is-nilpotent.md)
- [In a nilpotent p-group the maximal subgroups are exactly the subgroups of index p](in-a-nilpotent-p-group-the-maximal-subgroups-are-the-subgroups-of-index-p.md)
- [The maximal subgroups of a finite p-group are normal of index p](the-maximal-subgroups-of-a-finite-p-group-are-normal-of-index-p.md)
- [The number of maximal subgroups of a finite p-group](the-number-of-maximal-subgroups-of-a-finite-p-group.md)
- [A group of order p² is abelian for a prime p](a-group-of-order-p-squared-is-abelian.md)
- [A group of order p² is isomorphic to $C_p \times C_p$ or to $C_{p^2}$](a-group-of-order-p-squared-is-isomorphic-to-c-p-times-c-p-or-to-c-p-squared.md)
- [A group with a homomorphism to a cyclic group whose kernel is central is commutative](a-group-with-a-homomorphism-to-a-cyclic-group-with-central-kernel-is-commutative.md)
- [Center and commutator subgroup of a nonabelian group of order p³](center-and-commutator-subgroup-of-a-nonabelian-group-of-order-p-cubed.md)
- [A nonabelian group of order p³ has p² + p − 1 conjugacy classes](a-nonabelian-group-of-order-p-cubed-has-p-squared-plus-p-minus-one-conjugacy-classes.md)
- [Power of a product in a group of class at most two](power-of-a-product-in-class-at-most-two.md)
- [The pth-power map and cyclic complements in groups of order p³](pth-power-map-and-cyclic-complements-in-order-p-cubed.md)
- [The split extension in the exponent-p case of order p³](split-extension-in-the-exponent-p-case-of-order-p-cubed.md)
- [Two nonisomorphic nonabelian semidirect products of order p³](two-nonisomorphic-nonabelian-semidirect-products-of-order-p-cubed.md)
- [Classification of nonabelian groups of order p³ for p odd](classification-of-nonabelian-groups-of-order-p-cubed.md)

For $p=2$, see [A nonabelian group of order 8 is dihedral or quaternion](../../extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/nonabelian-groups-of-order-8.md).

## In Mathlib

- [p-group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L45 "IsPGroup")
- [The number of fixed points of a p-group acting on a finite set is congruent to the size of the set modulo p](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L314 "IsPGroup.card_modEq_card_fixedPoints")
- [A finite p-group is simple exactly when it has order p](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L393 "IsPGroup.isSimpleGroup_iff_card_eq")
