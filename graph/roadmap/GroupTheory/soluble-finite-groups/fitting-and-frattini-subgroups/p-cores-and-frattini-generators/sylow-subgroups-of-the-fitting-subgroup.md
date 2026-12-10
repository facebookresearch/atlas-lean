# Sylow subgroups of the Fitting subgroup

Fix a prime $p$ and a finite group $G$. The Fitting subgroup $F(G)$ has a unique Sylow $p$-subgroup. As a subgroup of $G$, it is the intersection of all the Sylow $p$-subgroups of $G$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Fitting subgroup](../../../subgroup-embedding/intersections-of-conjugate-nilpotent-subgroups/fitting-subgroup.md)
- [Sylow p-subgroup: a maximal p-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)

## Proof depends on

- [The $p$-core as the intersection of the Sylow $p$-subgroups](p-core-as-sylow-intersection.md) — Conrad’s proof of Theorem 3.3 uses the normality of the Sylow intersection and the fact that it contains the normal $p$-subgroups of $G$.

## Expansion

Prerequisites to attach: normality in $G$ of the Sylow factor of $F(G)$ and [nilpotence of finite $p$-groups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1077 "IsPGroup.isNilpotent") (Conrad, Theorem 3.3, p. 5).

## Sources

- K. Conrad, [*Subgroup series II*](https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries2.pdf), November 2024 PDF, §3, Theorem 3.3, p. 5.
