# Binary entropy

For a real number $p$, the binary entropy function is $p\log(p^{-1})+(1-p)\log((1-p)^{-1})$, with natural logarithm and Mathlib's real inverse and logarithm taking value zero at zero. On $[0,1]$ this gives the entropy in nats of a binary outcome.

## Idea

At $p=1/2$ the two alternatives are equally surprising and the entropy is $\log 2$. At either endpoint the result is zero because there is no uncertainty.

## Statements

- [Entropy of two complementary probabilities](entropy-of-two-complementary-probabilities.md) (`Real.binEntropy`)
