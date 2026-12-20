# Division and inverse data for a monoid

Let $M$ be a set with an associative multiplication and a two-sided identity $1$. Equip it with a unary operation $a\mapsto a^{-1}$, division, and integer powers. The division and power data satisfy $a/b=ab^{-1}$ for all $a,b\in M$. For every $a\in M$ and every natural number $n$, integer powers obey $a^0=1$, $a^{n+1}=a^n a$ and $a^{-(n+1)}=(a^{n+1})^{-1}$. These data and laws define a monoid with division and formal inverses; no equation $aa^{-1}=1$ is required.

Source: [Mathlib, `DivInvMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L145 "DivInvMonoid").
