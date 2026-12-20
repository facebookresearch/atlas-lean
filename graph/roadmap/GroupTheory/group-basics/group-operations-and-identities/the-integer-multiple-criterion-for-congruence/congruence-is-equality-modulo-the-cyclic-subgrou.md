# Congruence is equality modulo the cyclic subgroup

Let $G$ be an additive abelian group and $a,b,p\in G$. Additive congruence $a\equiv b\pmod p$ means that $ip+a=jp+b$ for some nonnegative integers $i,j$. It holds if and only if $a$ and $b$ have the same image in $G/\{np:n\in\mathbb Z\}$.

Source: Mathlib, [ModEq, line 29](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/ModEq.lean#L29 "AddCommGroup.modEq_iff_eq_mod_zmultiples").
