# Subsingleton sheaf H of flasque Shift Resolution

Let $X$ be a topological space, an object of `TopCat.{u}`, and consider sheaves of abelian groups on $X$ (sheaves on the site of open sets of $X$ with values in `AddCommGrpCat.{u}`). A sheaf is *flasque* when every restriction map $F(U) \to F(V)$, for open sets $V \subseteq U$, is surjective ([`TopCat.Sheaf.IsFlasque`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Flasque.lean#L68 "TopCat.Sheaf.IsFlasque")). Cohomology $H^n(F)$ is [`CategoryTheory.Sheaf.H`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H"), the group $\mathrm{Ext}^n(\mathbb{Z}, F)$. If a sheaf $F$ of abelian groups on $X$ admits a [flasque shift resolution](flasque-shift-resolution.md), then $H^{k+1}(F) = 0$ for every $k \ge 0$.

## Sources

- [`MathlibExt.Topology.Sheaves.subsingleton_sheafH_of_flasqueShiftResolution`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean#L467).
