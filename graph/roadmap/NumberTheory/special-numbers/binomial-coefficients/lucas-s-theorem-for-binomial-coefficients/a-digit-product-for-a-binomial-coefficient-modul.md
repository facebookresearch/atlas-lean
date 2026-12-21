# A digit product for a binomial coefficient modulo a prime

Let $p$ be prime and $a,n,k\in\mathbb N$ with $n,k<p^a$. Denote the base-$p$ digits by $n_i=\lfloor n/p^i\rfloor\bmod p$ and $k_i=\lfloor k/p^i\rfloor\bmod p$. Then

$$\binom nk\equiv\prod_{i=0}^{a-1}\binom{n_i}{k_i}\pmod p.$$

A binomial coefficient is zero when its lower entry exceeds its upper entry; for $a=0$ the product is empty.

Source: Mathlib, [Lucas, line 97](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Lucas.lean#L97 "Choose.choose_modEq_prod_range_choose_nat").
