# A difference of ceilings counts integer solutions

Let $a,b,v\in\mathbb Z$ and $r$ be a positive integer. The number of integers $x$ with $a\le x<b$ and $x\equiv v\pmod r$ (so $r$ divides $x-v$) is

$$\max\!\left(0,\left\lceil\frac{b-v}{r}\right\rceil-\left\lceil\frac{a-v}{r}\right\rceil\right).$$

Source: Mathlib, [CardIntervalMod, line 75](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/CardIntervalMod.lean#L75 "Int.Ico_filter_modEq_card").
