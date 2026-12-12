# The least exponent is carried to its image

Let $G$ be linearly ordered, $D$ partially ordered, $i:G\hookrightarrow D$ an order embedding, and $x$ a Hahn series on $G$ with coefficients in a set with zero. For $x\ne0$, let $a$ be the least exponent having nonzero coefficient in $x$. Then the least exponent having nonzero coefficient in its extension by zero $i_*x$ is $i(a)$. This does not require a linear order on all of $D$: the support of the image lies in the embedded chain.

Assign the zero series order $\infty$, a new greatest element. With $i(\infty)=\infty$ the same formula for the order holds for all series, including zero.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.orderTop_embDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L502 "HahnSeries.orderTop_embDomain").
