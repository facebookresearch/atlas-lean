# Homomorphisms to abelian groups factor through the abelianization

Every homomorphism from a group to an abelian group factors uniquely through the abelianization of the group.

Fix a [group](../../../group-basics/group.md) $G$ and an [abelian group](../../../group-basics/abelian-group.md) $A$. Sending a homomorphism $f \colon G \to A$ to the homomorphism $G^{\mathrm{ab}} \to A$ that $f$ induces on the [abelianization](../../../commutators-and-engel-conditions/abelianization.md) is a bijection from the homomorphisms $G \to A$ to the homomorphisms $G^{\mathrm{ab}} \to A$; its inverse sends a homomorphism $G^{\mathrm{ab}} \to A$ to its composite with the quotient map $G \to G^{\mathrm{ab}}$.

## Sources

- Mathlib, [`Group.Abelianization.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Abelianization/Defs.lean#L98 "Group.Abelianization.lift").
