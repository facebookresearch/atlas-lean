# Proper subgroups of the quaternion group of order eight are cyclic

Let $Q_8$ be the quaternion group of order eight. Every proper subgroup of $Q_8$, including the trivial subgroup, is cyclic.

## Depends on

- [Generalized quaternion group](../is-generalized-quaternion.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Subgroups of the standard cyclic subgroup of a generalized quaternion group](subgroups-of-the-standard-cyclic-subgroup.md)
- [Order of the elements in the other dicyclic coset](orders-outside-the-cyclic-subgroup.md)

## Remarks

Let $H$ be a proper subgroup of $Q_8$, and let $x$ be the standard generator of order four. If $H$ is contained in $\langle x\rangle$, the divisor-power description gives a generator for $H$. Otherwise pick $u\in H\setminus\langle x\rangle$. The element $u$ has order four, so $A=\langle u\rangle$ has four elements. If there were $v\in H\setminus A$, then $vA=\{va:a\in A\}$ would be another four-element subset of $H$. The sets $A$ and $vA$ are disjoint, because $va\in A$ for some $a\in A$ would imply $v\in A$. Their union would exhaust the eight elements of $Q_8$, contradicting that $H$ is proper. Hence $H=A$.

## Sources

- Keith Conrad, [*Generalized quaternions*](https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf), undated expository notes, §4, Theorem 4.2(1), p. 5, and Remark 4.4 and the proof of Corollary 4.6, p. 6.
