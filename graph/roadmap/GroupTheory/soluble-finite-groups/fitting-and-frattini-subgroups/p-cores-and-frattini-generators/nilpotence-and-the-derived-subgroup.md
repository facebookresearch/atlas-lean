# The commutator–Frattini criterion for nilpotence

For a finite group $G$, nilpotence is equivalent to the inclusion $[G,G]\leq\Phi(G)$, where $[G,G]$ is the commutator subgroup.

## Depends on

- [Nilpotent group](../../../commutators-and-engel-conditions/nilpotent-group.md)
- [Commutator subgroup of a group](../../../commutators-and-engel-conditions/commutator-subgroup.md)
- [Frattini subgroup](../../../finite-p-groups/frattini-quotients-of-p-groups/frattini-subgroup.md)

## Proof depends on

- [Characterizations of finite nilpotent groups](../../../commutators-and-engel-conditions/criteria-for-nilpotency/finite-nilpotent-groups/characterizations-of-finite-nilpotent-groups.md) — conditions 1 and 3 give Craven’s Exercise 2.7, p. 68, used in the proof of Proposition 2.15, p. 31.
- [A quotient is abelian exactly when the normal subgroup contains the commutator subgroup](../../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/a-quotient-is-abelian-exactly-when-the-normal-subgroup-contains-the-commutator-subgroup.md)
- [Correspondence theorem for groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md)
- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md) — Craven uses this in Proposition 2.15 for the quotient by a normal maximal subgroup.

## Expansion

- Prove that if $f:G\to N$ is a [group homomorphism](../../../semigroups-and-monoids/group-homomorphism.md) and $H$ is a [normal subgroup](../../../group-basics/normal-subgroup.md) of $N$, then the inverse image $f^{-1}(H)$ is a normal subgroup of $G$ (Mathlib, `Subgroup.Normal.comap`).

## Sources

- D. A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, §2.3, Proposition 2.15 (Wielandt), p. 31.
- Mathlib, [`Subgroup.Normal.comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L979 "Subgroup.Normal.comap"), for the normality of the inverse image of a normal subgroup.
