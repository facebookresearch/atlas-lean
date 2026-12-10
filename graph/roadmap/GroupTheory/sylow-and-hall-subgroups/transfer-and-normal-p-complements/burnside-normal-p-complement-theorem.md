# Burnside's normal p-complement theorem

Let $G$ be a finite group, let $p$ be prime and let $P$ be a Sylow $p$-subgroup of $G$. If $P\subseteq Z(N_G(P))$, then $G$ has a normal $p$-complement: there is a normal subgroup $K$ of order prime to $p$ with $G=KP$ and $K\cap P=\{1\}$.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md)
- [Normalizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)
- [Center of a group](../../group-basics/group-center.md)
- [Groups with a normal p-complement](../../conjugacy-classes/p-parts-of-conjugacy-class-sizes/has-normal-pcomplement.md)

## Proof depends on

- [Transfer on a Sylow subgroup central in its normalizer](restriction-of-transfer-to-a-sylow-subgroup-central-in-its-normalizer.md), for the transfer restricted to $P$
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for orders of elements of $P$
- [The kernel of a homomorphism from a group is a normal subgroup](../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md), for the normality of the transfer kernel
- [First isomorphism theorem for groups](../../group-basics/first-isomorphism-groups.md), for its index

## Remarks

The source's claims beyond the statement above. For the transfer $\tau$ to $P$, Craven's proof identifies the complement: “$\ker\tau$ is a normal $p$-complement for $G$” (*Finite Group Theory*, §1.3, proof of Theorem 1.21, p. 16). The [Mathlib kernel theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Transfer.lean#L279 "MonoidHom.ker_transferSylow_isComplement'") identifies this particular complement under the weaker finiteness assumptions that $P$ has finite index and there are finitely many Sylow $p$-subgroups.

## Sources

- David A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, §1.3, Theorem 1.21, including the definition immediately before it, p. 16.
