# Tensoring two module localization maps

Let $R$ be a commutative semiring, let $S$ be a multiplicative submonoid of $R$, and let $f:M\to M'$ and $g:N\to N'$ be $R$-linear maps of semimodules. Assume that each map exhibits its target as the localization of its source at $S$. The induced map

$$
f\otimes_R g:M\otimes_R N\longrightarrow M'\otimes_R N'
$$

then exhibits its target as the localization of $M\otimes_R N$ at $S$. Both tensor products in this formulation use $R$ as scalar semiring. The localized semimodules may be arbitrary models of the localizations.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00DL](https://stacks.math.columbia.edu/tag/00DL), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the tensor-localization lemma: its displayed isomorphism is for modules over rings, with the localized factors tensored over the localized ring. The pinned statement uses semimodules and the tensor of the two localization maps over the original semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.instIsLocalizedModuleTensorProductMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/BaseChange.lean#L119 "IsLocalization.instIsLocalizedModuleTensorProductMap").
