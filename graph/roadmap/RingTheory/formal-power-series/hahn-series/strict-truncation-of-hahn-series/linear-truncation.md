# Strict truncation as a linear endomorphism of Hahn series

Let $R$ be a unital semiring, $V$ a left $R$-module with commutative additive monoid, and $\Gamma$ a partially ordered set with decidable strict comparison. For each $c\in\Gamma$, the map $T_c$ on Hahn series with coefficients in $V$ that keeps precisely the coefficients at exponents $i<c$ is an $R$-linear endomorphism. Thus for Hahn series $x,y$ and $r\in R$,

$$T_c(x+y)=T_c(x)+T_c(y),\qquad T_c(rx)=r\,T_c(x).$$

The scalar acts on the coefficients. No multiplication of two coefficients or of two series is assumed.

## Sources

- Lou van den Dries, [*Truncation Structures*](https://arxiv.org/pdf/2512.22640v1), arXiv:2512.22640v1 (27 December 2025), §2, property (t4) and the following statement for the Hahn space, p. 3, for additivity and compatibility with scalars over the coefficient field and a linearly ordered index set. The semiring-module and partial-order hypotheses are those of the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.truncLTLinearMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Addition.lean#L548 "HahnSeries.truncLTLinearMap").
