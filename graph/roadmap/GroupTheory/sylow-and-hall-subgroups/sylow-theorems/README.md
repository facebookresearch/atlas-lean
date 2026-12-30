# Sylow theorems

Sylow $p$-subgroups and the parts of the Sylow theorems that the results on groups of small order use: conjugacy, the number of Sylow subgroups and its divisibility, normal Sylow subgroups, and the decomposition of a group whose Sylow subgroups are all normal. Sylow existence is the page in the parent folder; containment of $p$-subgroups in Sylow subgroups, transfer and Burnside's normal $p$-complement theorem are proved in Mathlib and linked below. Frattini's argument and the self-normalizing property of subgroups containing the normalizer of a Sylow subgroup are in the folder on [finite nilpotent groups](../../commutators-and-engel-conditions/criteria-for-nilpotency/finite-nilpotent-groups/README.md).

- [Sylow p-subgroup: a maximal p-subgroup](sylow-subgroup.md)
- [The order of a Sylow subgroup is coprime to its index](order-coprime-to-index.md)
- [Sylow p-subgroups are conjugate](sylow-subgroups-are-conjugate.md)
- [Sylow normalizers are abnormal](sylow-normalizers-are-abnormal.md)
- [The number of Sylow p-subgroups is congruent to 1 modulo p](number-of-sylow-subgroups-is-congruent-to-one.md)
- [The number of Sylow p-subgroups is the index of the normalizer of one of them](number-of-sylow-subgroups-is-the-index-of-a-normalizer.md)
- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](number-of-sylow-subgroups-divides-the-index.md)
- [A unique Sylow p-subgroup is normal](a-unique-sylow-subgroup-is-normal.md)
- [A finite group whose Sylow subgroups are all normal is the direct product of them](a-finite-group-with-normal-sylow-subgroups-is-their-direct-product.md)

## In Mathlib

- [A normal Sylow p-subgroup is the only Sylow p-subgroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L864 "Sylow.unique_of_normal")
- [Every Sylow p-subgroup of a subgroup is its intersection with a Sylow p-subgroup of the group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L234 "Sylow.exists_comap_subtype_eq")
- [Every p-subgroup lies in a Sylow p-subgroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L200 "IsPGroup.exists_le_sylow")
- [A normal Sylow p-subgroup is characteristic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L882 "Sylow.characteristic_of_normal")
- [The normalizer of a Sylow subgroup is self-normalizing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L892 "Sylow.normalizer_normalizer")
- [Transfer homomorphism to an abelian group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L146 "MonoidHom.transfer")
- [Burnside's normal p-complement theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L279 "MonoidHom.ker_transferSylow_isComplement'")
