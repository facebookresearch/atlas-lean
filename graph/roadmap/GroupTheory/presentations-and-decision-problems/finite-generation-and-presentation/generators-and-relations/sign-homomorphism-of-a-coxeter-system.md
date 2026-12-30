# The sign homomorphism of a Coxeter system

Let $M$ be a Coxeter matrix on a set $B$, and let $W$ be a group with a Coxeter system of matrix $M$ and simple reflections $s_i$ for $i\in B$. Write the additive group $\mathbb Z/2\mathbb Z$ multiplicatively as $\{+1,-1\}$, with the residues $0$ and $1$ denoted by $+1$ and $-1$, respectively. The length-parity homomorphism $\varepsilon:W\to\{+1,-1\}$, also called the sign homomorphism, satisfies $\varepsilon(s_i)=-1$ for every $i\in B$.

## Sources

- Mathlib, [`CoxeterSystem.lengthParity_simple`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coxeter/Length.lean#L132-L133 "CoxeterSystem.lengthParity_simple"), for the homomorphism [`CoxeterSystem.lengthParity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coxeter/Length.lean#L128-L130 "CoxeterSystem.lengthParity").
