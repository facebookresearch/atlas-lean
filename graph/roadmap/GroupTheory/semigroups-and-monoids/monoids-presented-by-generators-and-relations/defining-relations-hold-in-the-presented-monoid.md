# Defining relations hold in the presented monoid

Let $A$ be a set, $A^*$ the monoid of finite words over $A$ including the empty word, and $R$ any binary relation on $A^*$. Write $\pi_R$ for the [word map](word-map-to-a-presented-monoid.md) to the monoid presented by $A$ and $R$. For all $u,v\in A^*$,

$$
(u,v)\in R\quad\Longrightarrow\quad \pi_R(u)=\pi_R(v).
$$

Either word may be empty. The hypothesis refers to a pair in $R$ itself, not just in the congruence it generates.

## Sources

- Mathlib, [`PresentedMonoid.mk_eq_mk_of_rel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/PresentedMonoid/Basic.lean#L97 "PresentedMonoid.mk_eq_mk_of_rel").
