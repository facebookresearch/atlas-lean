# Localization preserves exactness at the middle term

Let $R$ be a commutative semiring with identity, $S$ a multiplicative submonoid of $R$, and $L,M,N$ semimodules over $R$. Suppose the $R$-linear maps $f:L\to M$ and $g:M\to N$ satisfy $\operatorname{im} f=\ker g$, where the kernel is the preimage of zero.

Write $S^{-1}h$ for the map on localizations sending $x/s$ to $h(x)/s$. Then

$$
\operatorname{im}(S^{-1}f)=\ker(S^{-1}g)\quad\text{in }S^{-1}M.
$$

Neither injectivity of $f$ nor surjectivity of $g$ is assumed.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (12.9.1), p. 73, and Theorem (12.20), p. 75, for modules over commutative rings.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for semimodules: [LocalizedModule.map_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Exact.lean#L26-L52), [LinearMap.exact_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Exact/Basic.lean#L239-L249) and [IsLocalizedModule.map_LocalizedModules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Basic.lean#L1278-L1283).
