# Binary entropy as a sum of weighted logarithms

For real $u$ and $p$, write $h(u)=-u\log u$ for the entropy summand ([A logarithm weighted by its argument](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-entropy-summand/a-logarithm-weighted-by-its-argument.md)) and $B(p)=p\log(p^{-1})+(1-p)\log((1-p)^{-1})$ for binary entropy ([Entropy of two complementary probabilities](entropy-of-two-complementary-probabilities.md)). Use the natural logarithm with $\log 0=0$ and $\log u=\log|u|$ for $u<0$, and take $0^{-1}=0$.

For every real $p$, including $0$ and $1$,

$$
B(p)=h(p)+h(1-p).
$$

## Sources

- Mathlib, [`Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L72-L73 "Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub"), with [`Real.binEntropy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L64 "Real.binEntropy") and [`Real.negMulLog`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean#L163 "Real.negMulLog").
