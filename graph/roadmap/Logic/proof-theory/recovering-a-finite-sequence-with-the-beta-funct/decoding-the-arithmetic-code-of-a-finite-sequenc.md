# Decoding the arithmetic code of a finite sequence

Gödel's $\beta$-function lemma uses the following pairing of natural numbers: $\langle a,b\rangle=b^2+a$ if $a<b$, and $\langle a,b\rangle=a^2+a+b$ otherwise. Every natural number $n$ has a unique such pair. For $n=\langle a,b\rangle$ and a natural index $i$, define $\beta(n,i)=a\bmod ((i+1)b+1)$.

Given a list $l=(l_0,\ldots,l_{m-1})$ of natural numbers, set $b=(1+\max(\{m\}\cup\{l_i:i<m\}))!$ and $q_i=(i+1)b+1$. Take the unique natural number $a<\prod_{i<m}q_i$ satisfying $a\equiv l_i\pmod{q_i}$ for every $i<m$. The code of $l$ is $\langle a,b\rangle$. Then $\beta(\langle a,b\rangle,i)=l_i$ for all $i<m$. For the empty list the product is one and there is no index to test. The lemma makes no claim for $i\ge m$.

## Sources

- Mathlib, [`Nat.beta_unbeta_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Godel/GodelBetaFunction.lean#L102 "Nat.beta_unbeta_coe").
- Mathlib, [pairing two natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L37 "Nat.pair") and [recovering the pair](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L42 "Nat.unpair").
- Mathlib, [the finite Chinese remainder construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/ChineseRemainder.lean#L165 "Nat.chineseRemainderOfFinset") and [its product bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/ChineseRemainder.lean#L170 "Nat.chineseRemainderOfFinset_lt_prod").
