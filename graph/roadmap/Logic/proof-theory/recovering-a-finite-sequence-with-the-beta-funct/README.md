# Recovering a finite sequence with the beta function

Gödel's $\beta$-function lemma uses the following pairing of natural numbers: $\langle a,b\rangle=b^2+a$ if $a<b$, and $\langle a,b\rangle=a^2+a+b$ otherwise. Every natural number $n$ has a unique such pair. For $n=\langle a,b\rangle$ and a natural index $i$, define $\beta(n,i)=a\bmod ((i+1)b+1)$.

Given a list $l=(l_0,\ldots,l_{m-1})$ of natural numbers, set $b=(1+\max(\{m\}\cup\{l_i:i<m\}))!$ and $q_i=(i+1)b+1$. Take the unique natural number $a<\prod_{i<m}q_i$ satisfying $a\equiv l_i\pmod{q_i}$ for every $i<m$. The code of $l$ is $\langle a,b\rangle$. Then $\beta(\langle a,b\rangle,i)=l_i$ for all $i<m$. For the empty list the product is one and there is no index to test. The lemma makes no claim for $i\ge m$.

## Idea

For $i<j<m$, a prime dividing both $q_i$ and $q_j$ would divide their difference $(j-i)b$. Since $j-i$ divides the factorial $b$, that prime would divide $b$ whether it divides $j-i$ or $b$. But then $q_i=(i+1)b+1$ is congruent to one modulo that prime. Thus the moduli are pairwise coprime, and the Chinese remainder theorem gives a single $a$ below their product with the required residues. Each $q_i$ exceeds $l_i$, so the remainder is the entry itself, not just a number congruent to it.

## Statements

- [Decoding the arithmetic code of a finite sequence](decoding-the-arithmetic-code-of-a-finite-sequenc.md) (`Nat.beta_unbeta_coe`).

## In Mathlib

- [The decoder takes a remainder using the two components of a paired natural number](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L91 "Nat.beta").
- [The encoder solves simultaneous congruences and pairs the solution with the modulus parameter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L95 "Nat.unbeta").
