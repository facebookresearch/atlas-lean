# Semidirect products and split extensions

Semidirect products and their recognition inside a group, isomorphism criteria for semidirect products, standard examples and non-examples (dihedral and symmetric groups, cyclic groups of prime-power order, the quaternion group), Z-groups and groups of squarefree order, group extensions and splittings, central extensions and extensions with complete kernel. The subfolder on groups of small order lists the groups of several small orders, including examples that do not split. The equivalence of extensions, the equivalence of a split extension with a semidirect product, and the existence part of the Schur–Zassenhaus theorem are proved in Mathlib and linked below; conjugacy of complements is the Schur–Zassenhaus page in the parent folder. The classification of extensions with abelian kernel by second cohomology belongs to group cohomology.

- [Semidirect product of groups](semidirect-product.md)
- [A group with a normal subgroup and a complement is a semidirect product](a-group-with-a-normal-subgroup-and-a-complement-is-a-semidirect-product.md)
- [Compatible isomorphisms of the factors give an isomorphism of semidirect products](compatible-isomorphisms-of-factors-give-an-isomorphism-of-semidirect-products.md)
- [Semidirect products by a finite cyclic group with conjugate images are isomorphic](semidirect-products-by-a-finite-cyclic-group-with-conjugate-images-are-isomorphic.md)
- [In a semidirect product the acting factor is normal exactly when the action is trivial](the-acting-factor-of-a-semidirect-product-is-normal-iff-the-action-is-trivial.md)
- [The dihedral group is a semidirect product of its rotations and a reflection](the-dihedral-group-is-a-semidirect-product-of-its-rotations-and-a-reflection.md)
- [The symmetric group is a semidirect product of the alternating group and a transposition](symmetric-group-as-a-semidirect-product-of-the-alternating-group.md)
- [Every automorphism is induced by an inner automorphism of a semidirect product with an infinite cyclic group](every-automorphism-is-induced-by-an-inner-automorphism-of-a-semidirect-product.md)
- [A cyclic group of order pⁿ with n ≥ 2 is not a semidirect product of proper subgroups](a-cyclic-group-of-order-p-to-the-n-is-not-a-semidirect-product-of-proper-subgroups.md)
- [The quaternion group is not a semidirect product of proper subgroups](the-quaternion-group-is-not-a-semidirect-product-of-proper-subgroups.md)
- [Z-group: a group whose Sylow subgroups are all cyclic](z-group.md)
- [A finite group is a Z-group exactly when it is a semidirect product of two cyclic subgroups of coprime orders](a-finite-group-is-a-z-group-iff-a-semidirect-product-of-coprime-cyclic-subgroups.md)
- [A group of squarefree order is a semidirect product of two cyclic groups](a-group-of-squarefree-order-is-a-semidirect-product-of-two-cyclic-groups.md)
- [Group extension](group-extension.md)
- [Splitting of a group extension](splitting-of-a-group-extension.md)
- [Central extension](central-extension.md)
- [A central extension has abelian kernel](central-extension-abelian-kernel.md)
- [A semidirect-product extension is central exactly when the action is trivial and the kernel is abelian](a-semidirect-product-extension-is-central-iff-the-action-is-trivial-and-the-kernel-abelian.md)
- [An extension with complete kernel is a direct product](an-extension-of-a-complete-group-is-a-direct-product.md)
- [Groups of small order](groups-of-small-order/README.md)

## In Mathlib

- [A semidirect product with trivial action is the direct product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SemidirectProduct.lean#L188 "SemidirectProduct.mulEquivProd")
- [Equivalence of group extensions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupExtension/Defs.lean#L155 "GroupExtension.Equiv")
- [A split extension is equivalent to a semidirect product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupExtension/Basic.lean#L154 "GroupExtension.Splitting.semidirectProductToGroupExtensionEquiv")
- [Schur–Zassenhaus theorem: existence of complements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SchurZassenhaus.lean#L277 "Subgroup.exists_right_complement'_of_coprime")
