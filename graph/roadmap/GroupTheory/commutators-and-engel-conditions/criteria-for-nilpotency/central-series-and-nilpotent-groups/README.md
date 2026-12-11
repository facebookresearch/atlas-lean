# Central series and nilpotent groups

The upper and lower central series, the nilpotency class and the agreement of the two series' lengths, the characterization of nilpotency class through iterated commutators, and the description of the commutator subgroup as the smallest normal subgroup with abelian quotient; closure of nilpotency under subgroups, quotients, direct products and extensions by a normal subgroup inside the upper central series; nilpotent groups are solvable, satisfy the normalizer condition, and have every nontrivial normal subgroup meeting the center. Commutators are $[x, y] = x y x^{-1} y^{-1}$. The characterizations of finite nilpotent groups are in [Finite nilpotent groups](../finite-nilpotent-groups/README.md). The [definition of a nilpotent group](../../nilpotent-group.md) and the [nontriviality of its center](../../nilpotent-group-nontrivial-center.md) are in the folder on commutators and Engel conditions; the Fitting subgroup is in the folder on Fitting and Frattini structure.

- [Upper central series](upper-central-series.md)
- [Lower central series](lower-central-series.md)
- [Nilpotency class](nilpotency-class.md)
- [A group is nilpotent exactly when its lower central series reaches the identity](a-group-is-nilpotent-exactly-when-its-lower-central-series-reaches-the-identity.md)
- [The upper and lower central series of a nilpotent group have the same length](the-upper-and-lower-central-series-of-a-nilpotent-group-have-the-same-length.md)
- [Nilpotency class at most m through iterated commutators](nilpotency-class-through-iterated-commutators.md)
- [A quotient is abelian exactly when the normal subgroup contains the commutator subgroup](a-quotient-is-abelian-exactly-when-the-normal-subgroup-contains-the-commutator-subgroup.md)
- [Subgroups of nilpotent groups are nilpotent](subgroups-of-nilpotent-groups-are-nilpotent.md)
- [Quotients of nilpotent groups are nilpotent](quotients-of-nilpotent-groups-are-nilpotent.md)
- [A direct product of two nilpotent groups is nilpotent](a-direct-product-of-two-nilpotent-groups-is-nilpotent.md)
- [A group is nilpotent if its quotient by a normal subgroup inside the upper central series is](nilpotent-modulo-a-normal-subgroup-in-the-upper-central-series.md)
- [Nilpotent groups are solvable](nilpotent-groups-are-solvable.md)
- [Nilpotent groups satisfy the normalizer condition](nilpotent-groups-satisfy-the-normalizer-condition.md)
- [A nontrivial normal subgroup of a nilpotent group meets the center nontrivially](a-nontrivial-normal-subgroup-of-a-nilpotent-group-meets-the-center-nontrivially.md)

## In Mathlib

- [The lower central series reaches the identity at the nilpotency class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L502 "Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le")
- [The upper central series reaches the group at the nilpotency class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L432 "Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le")
- [Surjective images of nilpotent groups are nilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L611 "Group.nilpotent_of_surjective")
- [A group mapping onto a nilpotent group with central kernel is nilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L582 "Subgroup.isNilpotent_of_ker_le_center")
- [Nilpotency class of a central extension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L596 "Group.nilpotencyClass_le_of_ker_le_center")
- [A finite nilpotent group has a normal subgroup of every order dividing the group order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1157 "Group.IsNilpotent.exists_normal_card_eq_of_dvd_card")
- [Elements of coprime orders commute in a nilpotent group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1014 "Group.IsNilpotent.commute_of_orderOf_coprime")
- [The commutator of two characteristic subgroups is characteristic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Commutator/Basic.lean#L379 "Subgroup.commutator_characteristic")
