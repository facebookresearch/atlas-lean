# Localizing Hom with a finitely presented source

Let $R$ be a commutative ring with identity and $S$ a multiplicative submonoid of $R$. Let $M$ be a finitely presented $R$-module and $N$ any $R$-module. Write $\operatorname{Hom}_A$ for the module of linear maps over a commutative ring $A$.

The canonical comparison is an $R$-linear isomorphism

$$
S^{-1}\operatorname{Hom}_R(M,N)
\xrightarrow{\ \sim\ }
\operatorname{Hom}_{S^{-1}R}(S^{-1}M,S^{-1}N).
$$

Here the action of $R$ comes from $R\to S^{-1}R$. For $f:M\to N$ linear over $R$, the comparison sends $f/1$ to the map $m/s\mapsto f(m)/s$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (12.9.1)–(12.9.2), p. 73, and Proposition (12.25), p. 76, the case of a finitely presented source.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.FinitePresentation.linearEquivMapExtendScalars and its application to $f/1$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L656-L666), [IsLocalizedModule.linearEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LocalizedModule/Basic.lean#L981-L987) for the scalar ring, and [LocalizedModule.map_mk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Module.lean#L297-L308).
