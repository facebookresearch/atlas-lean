# Semiconjugacy for integer powers in a group with zero

Let $G$ be a monoid with an absorbing element $0\ne1$. Assume that each nonzero $g\in G$ has a two-sided inverse $g^{-1}$, and set $0^{-1}=0$; this is a group with zero. Suppose $a,x,y\in G$ and $a$ semiconjugates $x$ to $y$, meaning $ax=ya$. Then $ax^m=y^m a$ for every integer $m$, even when one of the elements is zero. For $z\in G$, the zeroth power is $z^0=1$, and a negative exponent means $z^{-k}=(z^k)^{-1}$ for a positive integer $k$.

Source: [Mathlib, `SemiconjBy.zpow_right₀`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Semiconj.lean#L62 "SemiconjBy.zpow_right₀").
