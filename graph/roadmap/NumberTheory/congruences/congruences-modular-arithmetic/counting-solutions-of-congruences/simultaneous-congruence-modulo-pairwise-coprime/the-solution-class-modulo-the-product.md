# The solution class modulo the product

For natural numbers $a,b$ and a finite sequence of pairwise coprime natural moduli $m_i$, the congruence $a\equiv b\pmod{\prod_i m_i}$ holds if and only if $a\equiv b\pmod {m_i}$ for every index $i$. An empty product is one, and congruence modulo zero means equality.

Source: Mathlib, [ChineseRemainder, line 35](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/ChineseRemainder.lean#L35 "Nat.modEq_list_prod_iff").
