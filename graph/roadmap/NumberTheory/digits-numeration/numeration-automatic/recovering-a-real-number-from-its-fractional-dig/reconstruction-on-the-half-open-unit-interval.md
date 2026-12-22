# Reconstruction on the half-open unit interval

Let $b\ge2$ be a natural base and let $0\le x<1$ be real. For $i\ge0$, take $d_i$ to be the remainder modulo $b$ of $\lfloor b^{i+1}x\rfloor$. Then

$$\sum_{i=0}^\infty \frac{d_i}{b^{i+1}}=x.$$

Source: Mathlib, [OfDigits, line 158](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/OfDigits.lean#L158 "Real.ofDigits_digits").
