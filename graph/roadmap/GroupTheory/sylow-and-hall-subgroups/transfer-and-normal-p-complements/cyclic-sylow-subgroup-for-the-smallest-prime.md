# A cyclic Sylow subgroup for the smallest prime has a normal complement

Let $G$ be a finite group of order greater than one and let $p$ be the least prime divisor of $|G|$. If its Sylow $p$-subgroups are cyclic, then $G$ has a normal $p$-complement.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md)
- [Cyclic group](../../group-basics/cyclic-groups/cyclic-group.md)
- [Groups with a normal p-complement](../../conjugacy-classes/p-parts-of-conjugacy-class-sizes/has-normal-pcomplement.md)

## Proof depends on

- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md), for the automorphism group of a cyclic Sylow subgroup
- [Normalizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md), for conjugation of the Sylow subgroup by its normalizer
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md), for the kernel of this conjugation action
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md), to identify $N_G(P)/C_G(P)$ with the image of the conjugation action on $P$
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the order divisibilities of this quotient
- [Burnside's normal p-complement theorem](burnside-normal-p-complement-theorem.md), once the normalizer centralizes the Sylow subgroup

## Remarks

The relevant [Mathlib statement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L343 "IsCyclic.isComplement'") specifies the complement as a transfer kernel.

## Sources

- David A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, Proposition 0.12(i), p. 3, for the order of the automorphism group of a cyclic group of prime-power order; §1.3, Corollary 1.22 and its proof, p. 16.
