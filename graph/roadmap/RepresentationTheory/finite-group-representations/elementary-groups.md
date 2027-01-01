# Elementary groups in Brauer induction

Fix a prime $p$. A finite group $E$ is **$p$-elementary** if there is an isomorphism
$E \cong P \times C$, where $|P|=p^a$ for some integer $a\ge 0$ and $C$ is a finite cyclic
group with $p\nmid |C|$. Either factor, or both, may be trivial.

Call $E$ **elementary** if it is $p$-elementary for at least one prime $p$. An elementary
subgroup is a subgroup that is elementary as a group in its own right.

## Depends on

- [Isomorphism of groups](../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Direct product of two groups](../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Finite $p$-groups and their orders](../../GroupTheory/finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md)
- [Cyclic group](../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Subgroup](../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

None.

## Expansion

The fixed-prime predicate and the existential predicate play different roles. A breakdown
should distinguish them and record how the two factors behave under passage to subgroups
and quotients, the two operations used in Brauer induction.

## Sources

The direct product convention is inherited. Its order formulation is derived here from
the finite $p$-group criterion. The literature credit is for terminology only.

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`IsPGroup.iff_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PGroup.lean#L176 "IsPGroup.iff_card").
- K. Česnavičius, [*Local factors valued in normal domains*](https://webusers.imj-prg.fr/~kestutis.cesnavicius/epsilon-schemes.pdf), author's version of 15 October 2014, §5.2 (not read; unverified).
