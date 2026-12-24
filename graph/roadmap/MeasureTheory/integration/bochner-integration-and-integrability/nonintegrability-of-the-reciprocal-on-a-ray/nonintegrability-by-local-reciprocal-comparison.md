# Nonintegrability by local comparison with the reciprocal

Let $F$ be a normed abelian group, written additively, and let $f:\mathbb R\to F$. Let $a,b$ be distinct real numbers and let $c$ lie in the closed interval $I=[\min(a,b),\max(a,b)]$, possibly at an endpoint.

Suppose there are constants $C>0$ and $\delta>0$ such that, for every real $x$ with $0<|x-c|<\delta$,

$$
\frac{1}{|x-c|}\le C\,\|f(x)\|.
$$

Then $f$ is not interval integrable between $a$ and $b$ with respect to Lebesgue measure.

## Sources

- Mathlib, [`not_intervalIntegrable_of_sub_inv_isBigO_punctured`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/NonIntegrable.lean#L173 "not_intervalIntegrable_of_sub_inv_isBigO_punctured").
