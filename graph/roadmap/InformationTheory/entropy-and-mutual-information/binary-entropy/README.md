# Binary entropy

For a real number $p$, the binary entropy function is $p\log(p^{-1})+(1-p)\log((1-p)^{-1})$. Here $0^{-1}=0$, and the real natural logarithm satisfies $\log 0=0$ and $\log x=\log\lvert x\rvert$ for $x<0$. On $[0,1]$ this gives the entropy in nats of a binary outcome.

## Idea

At $p=1/2$ the two alternatives are equally surprising and the entropy is $\log 2$. At either endpoint the result is zero because there is no uncertainty.

## Statements

- [Entropy of two complementary probabilities](entropy-of-two-complementary-probabilities.md) (`Real.binEntropy`)
- [Binary entropy as a sum of weighted logarithms](binary-entropy-as-a-sum-of-weighted-logarithms.md): the form with a logarithm of each argument rather than its reciprocal.
