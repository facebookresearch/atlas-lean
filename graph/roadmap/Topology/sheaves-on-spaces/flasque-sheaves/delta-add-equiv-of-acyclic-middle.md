# Delta Add Equiv Of Acyclic Middle

Let $(C, J)$ be a site such that presheaves of abelian groups (`AddCommGrpCat.{w}`) on it can be sheafified and the category of abelian sheaves has Ext groups (in a universe `w′`). Sheaf cohomology $H^n(F)$ is [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H"), the group $\mathrm{Ext}^n(\mathbb{Z}, F)$ in the category of abelian sheaves, where $\mathbb{Z}$ is the constant sheaf. Let $S \colon 0 \to X_1 \to X_2 \xrightarrow{\,g\,} X_3 \to 0$ be a short exact sequence of abelian sheaves, with connecting homomorphisms $\delta \colon H^n(X_3) \to H^{n+1}(X_1)$. If $H^{k+1}(X_2) = 0$ for every $k \ge 0$, then for every $n \ge 1$ the connecting homomorphism is an isomorphism of abelian groups $H^n(X_3) \cong H^{n+1}(X_1)$; this is that isomorphism, whose underlying map is $\delta$ ([bijectivity](delta-bijective-of-acyclic-middle.md)).

## Sources

- [`MathlibExt.Topology.Sheaves.deltaAddEquivOfAcyclicMiddle`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L110).
