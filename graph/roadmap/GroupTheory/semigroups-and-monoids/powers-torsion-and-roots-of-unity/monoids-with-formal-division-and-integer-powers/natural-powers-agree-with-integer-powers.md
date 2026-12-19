# Natural powers agree with integer powers

Let $M$ be a monoid with identity $1$, a formal inverse $x\mapsto x^{-1}$, division given by $x/y=xy^{-1}$, and an integer-power operation $P_k(x)$ for $k\in\mathbb Z$. For each $x\in M$, the exponent zero gives $P_0(x)=1$. For every nonnegative integer $m$, the successor rule is $P_{m+1}(x)=P_m(x)x$, and the negative-exponent rule is $P_{-(m+1)}(x)=(P_{m+1}(x))^{-1}$. No assumption that $xx^{-1}=1$ is required.

For every $a\in M$ and every natural number $n$, $P_n(a)=a^n$, where the right side is the ordinary monoid power (the product of $n$ copies of $a$, with the empty product equal to $1$).

Sources:

- [Mathlib, `zpow_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L217 "zpow_natCast").
- [Mathlib, `DivInvMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/DivInvMonoid.lean#L145 "DivInvMonoid").
