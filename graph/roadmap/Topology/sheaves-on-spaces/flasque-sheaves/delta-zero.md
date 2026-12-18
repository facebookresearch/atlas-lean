# Delta Zero

Let $(C, J)$ be a site such that presheaves of abelian groups (`AddCommGrpCat.{w}`) on it can be sheafified and the category of abelian sheaves has Ext groups (in a universe `w′`). Sheaf cohomology $H^n(F)$ is [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H"), the group $\mathrm{Ext}^n(\mathbb{Z}, F)$ in the category of abelian sheaves, where $\mathbb{Z}$ is the constant sheaf. Let $S \colon 0 \to X_1 \to X_2 \xrightarrow{\,g\,} X_3 \to 0$ be a short exact sequence of abelian sheaves, with connecting homomorphisms $\delta \colon H^n(X_3) \to H^{n+1}(X_1)$. Let $T$ be a terminal object of $C$, and write $X_i(T)$ for the group of sections of $X_i$ over $T$. The *degree-zero connecting map* is the additive map $X_3(T) \to H^1(X_1)$ obtained by identifying $X_3(T)$ with $H^0(X_3)$ and applying $\delta \colon H^0(X_3) \to H^1(X_1)$.

## Sources

- [`MathlibExt.Topology.Sheaves.deltaZero`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L119).
