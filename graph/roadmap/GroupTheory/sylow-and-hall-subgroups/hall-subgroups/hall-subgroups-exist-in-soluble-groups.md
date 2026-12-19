# Hall's theorem: soluble groups have Hall π-subgroups

Let $G$ be a finite soluble group and let $\pi$ be a set of primes. Then $G$ has a Hall $\pi$-subgroup: a subgroup $H$ such that every prime divisor of $|H|$ lies in $\pi$ and no prime divisor of $|G : H|$ lies in $\pi$. Equivalently, $|H|$ is the $\pi$-part of $|G|$, the largest divisor of $|G|$ all of whose prime divisors lie in $\pi$.

## Depends on

- [Hall π-subgroups](is-hall-pi-subgroup-4.md)
- [Solvable group](../../soluble-finite-groups/solvable-group.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

- Prove that every nontrivial finite soluble group $G$ contains a minimal normal subgroup $N \trianglelefteq G$ that is an elementary abelian $p$-group of order $p^k$ for some prime $p$ and integer $k \ge 1$ (not covered in Craven, 2008, Theorem 1.8).
- Prove that if $N \trianglelefteq G$ has prime-power order $p^k$ with $p \in \pi$ and $G / N$ has a Hall $\pi$-subgroup $K / N$, then $K$ is a Hall $\pi$-subgroup of $G$ (not covered in Craven, 2008, Theorem 1.8).
- Prove that if $N \trianglelefteq G$ has prime-power order $p^k$ with $p \notin \pi$ and $G / N$ has a Hall $\pi$-subgroup $K / N$, then $\gcd(|N|, |K : N|) = 1$ and every right complement $H$ of $N$ in $K$ is a Hall $\pi$-subgroup of $G$ (not covered in Craven, 2008, Theorem 1.8).
- Prove that if $N$ is a normal subgroup of a finite group $K$ with $\gcd(|N|, |K : N|) = 1$, then $N$ admits a right complement $H \le K$ with $N H = K$ and $N \cap H = \{1\}$ (Mathlib, `Subgroup.exists_right_complement'_of_coprime`, `Mathlib/GroupTheory/SchurZassenhaus.lean#L277`).

## Sources

- David A. Craven, *The Theory of p-Groups*, Hilary Term 2008, [author-hosted notes](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/pgroups.pdf), Theorem 1.8.
- Mathlib (`fc4f59e5`), [`Subgroup.exists_right_complement'_of_coprime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SchurZassenhaus.lean#L277 "Subgroup.exists_right_complement'_of_coprime").
