# Is Iso excision Homology Map

Let $X$ be a topological space in universe $w$ and $R$ an abelian group in universe $u$, with $w$ no larger than $u$ (`UnivLE.{w, u}`). Let $A, B \subseteq X$ with $X = \operatorname{int} A \cup \operatorname{int} B$. For every $n \in \mathbb N$, the inclusion of pairs $(B, A \cap B) \to (X, A)$ induces an isomorphism $H_n(B, A \cap B; R) \to H_n(X, A; R)$ of relative singular homology with coefficients in $R$.

## Sources

- [`AlgebraicTopology.isIso_excisionHomologyMap`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SingularHomology/Excision/Excision.lean#L392).
