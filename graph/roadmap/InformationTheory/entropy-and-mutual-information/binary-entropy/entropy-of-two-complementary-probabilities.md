# Entropy of two complementary probabilities

For a real number $p$, the binary entropy function is $p\log(p^{-1})+(1-p)\log((1-p)^{-1})$, with natural logarithm and Mathlib's real inverse and logarithm taking value zero at zero. On $[0,1]$ this gives the entropy in nats of a binary outcome.

Source: Mathlib, [`Real.binEntropy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L64 "Real.binEntropy").
