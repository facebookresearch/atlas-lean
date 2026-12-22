# Transporting an absorbing element with the monoid

Given a bijection $e:X\to Y$ with specified inverse and a monoid with zero on $Y$, the transported monoid with zero on $X$ has zero $e^{-1}(0_Y)$, identity $e^{-1}(1_Y)$, product $x\cdot y=e^{-1}(e(x)e(y))$ and natural powers $x^n=e^{-1}(e(x)^n)$ for $x,y\in X$ and $n\in\mathbb N$.

Source: [Mathlib, `Equiv.monoidWithZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/TransferInstance.lean#L52 "Equiv.monoidWithZero").
