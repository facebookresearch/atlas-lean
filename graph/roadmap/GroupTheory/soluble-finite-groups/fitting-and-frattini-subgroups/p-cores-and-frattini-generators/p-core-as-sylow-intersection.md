# The $p$-core as the intersection of the Sylow $p$-subgroups

Let $p$ be a prime and $G$ a finite group. The elements that belong to every Sylow $p$-subgroup of $G$ form precisely $O_p(G)$, the largest normal $p$-subgroup of $G$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [The $p$-core of a group](../../../finite-simple-groups/baer-suzuki-theorem/p-core.md)
- [Sylow p-subgroup: a maximal p-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)

## Proof depends on

- [Sylow p-subgroups are conjugate](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroups-are-conjugate.md)

## Expansion

- Prove that every [subgroup](../../../group-basics/subgroup.md) $P$ of $G$ in which each element $g$ satisfies $g^{p^k}=1$ for some $k\ge0$ is contained in some Sylow $p$-subgroup of $G$ (Mathlib, `IsPGroup.exists_le_sylow`).

## Sources

- D. A. Craven, [*Finite Group Theory*](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/finitegroups2012.pdf), Hilary Term 2012, Exercise 1.2(iv), p. 66; see also the Sylow conjugacy argument in the solutions, p. 83.
- Mathlib, [`IsPGroup.exists_le_sylow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Sylow.lean#L200 "IsPGroup.exists_le_sylow"), for the containment of a $p$-subgroup in a Sylow $p$-subgroup.
