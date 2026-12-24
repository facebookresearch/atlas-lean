# Squarefreeness from the list of prime factors

Let $n$ be a nonzero natural number. It is squarefree, meaning that no square of a prime divides it, if and only if its list of prime factors counted with multiplicity contains no repeated entry. The list for $1$ is empty. The nonzero hypothesis is needed: the list for $0$ is also empty, but every prime square divides $0$.

Source: Mathlib, [`Nat.squarefree_iff_nodup_primeFactorsList`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Squarefree.lean#L33 "Nat.squarefree_iff_nodup_primeFactorsList").
