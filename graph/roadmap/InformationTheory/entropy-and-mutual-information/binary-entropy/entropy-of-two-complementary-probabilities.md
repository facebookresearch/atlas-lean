# Entropy of two complementary probabilities

For a real number $p$, the binary entropy function is $p\log(p^{-1})+(1-p)\log((1-p)^{-1})$. Here $0^{-1}=0$, and the real natural logarithm satisfies $\log 0=0$ and $\log x=\log\lvert x\rvert$ for $x<0$. On $[0,1]$ this gives the entropy in nats of a binary outcome.

Source: Mathlib, [`Real.binEntropy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L64 "Real.binEntropy").
