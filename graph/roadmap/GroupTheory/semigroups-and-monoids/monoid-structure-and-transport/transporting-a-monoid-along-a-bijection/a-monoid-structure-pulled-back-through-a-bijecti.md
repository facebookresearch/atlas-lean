# A monoid structure pulled back through a bijection

Let $e:X\to Y$ be a bijection with specified inverse, and let $Y$ be a monoid. The transported monoid on $X$ has identity $e^{-1}(1_Y)$ and product $x\cdot y=e^{-1}(e(x)e(y))$. Its natural powers are $x^n=e^{-1}(e(x)^n)$ for every $n\in\mathbb N$.

Source: [Mathlib, `Equiv.monoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/TransferInstance.lean#L159 "Equiv.monoid").
