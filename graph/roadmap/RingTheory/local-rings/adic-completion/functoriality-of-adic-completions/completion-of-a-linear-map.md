# The map on completions induced by a linear map

For an ideal $I$ of a commutative ring $R$ with identity and $R$-modules $M,N$, write hats for $I$-adic completion. There is an $R$-linear assignment

$$
\operatorname{Hom}_R(M,N)\longrightarrow\operatorname{Hom}_{\widehat R}(\widehat M,\widehat N),\qquad f\longmapsto\widehat f.
$$

Its value on $f$ acts on the $n$th coordinate by the map $M/I^nM\to N/I^nN$ induced by $f$. Scalars in $R$ act on the target Hom module through $R\to\widehat R$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.1), p. 131, for the linear completion functor; (22.8), pp. 132–133, for its residue coordinates.
- The Stacks Project, [Commutative Algebra, §10.96 (Tag 00M9)](https://stacks.math.columbia.edu/tag/00M9), revision 58aa52616ac4dd2abbe09658e4f090f126371076, construction and induced map before Lemma 10.96.1.
- Mathlib: [AdicCompletion.map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Functoriality.lean#L108 "AdicCompletion.map").
