# A non-nilpotent group with a cyclic subgroup of index two has a dihedral quotient

Let $G$ be a finite group that has a cyclic subgroup $C$ with $[G:C]=2$. If $G$ is not nilpotent, then there are an odd prime $p$ that divides $|C|$ and a normal subgroup $N$ of $G$ such that $G/N$ is isomorphic to the dihedral group $D_p$ of order $2p$.

## Expansion

The result is derived here. A good expansion adds the Lean proof: it writes the conjugation action on $C$ as $x\mapsto x^r$ with $r^2\equiv1$ modulo $|C|$. Either $r\equiv-1$ modulo an odd prime divisor $p$ of $|C|$, and the subgroup of index $p$ in $C$ serves as $N$, or the elements of odd order in $C$ are central.

## Depends on

- [Cyclic subgroups](../../../group-basics/cyclic-subgroup.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group](../../../group-basics/quotient-group.md)
- [Nilpotent group](../../../commutators-and-engel-conditions/nilpotent-group.md)
- [Dihedral group](../../../group-basics/products-and-standard-examples/dihedral-group.md)

## Proof depends on

- [A subgroup of index two is normal](../../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md): so every subgroup of the normal subgroup $C$ is normal in $G$.
- [Dihedral groups from a cyclic subgroup of index two](../../nonempty-mul-equiv-dihedral-group-of-ind.md)
- [A finite p-group is nilpotent](../../../finite-p-groups/basic-structure-of-finite-p-groups/a-finite-p-group-is-nilpotent.md)
- [A group is nilpotent if its quotient by a normal subgroup inside the upper central series is](../../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/nilpotent-modulo-a-normal-subgroup-in-the-upper-central-series.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 1.17, for the dihedral groups. The result is derived here.
