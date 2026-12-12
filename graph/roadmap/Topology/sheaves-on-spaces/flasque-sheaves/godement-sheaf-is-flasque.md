# The Godement sheaf is flasque

Let $X$ be a topological space, an object of `TopCat.{u}`, and $F$ a sheaf of abelian groups on $X$ (values in `AddCommGrpCat.{u}`), with stalks $F_x$. Its Godement sheaf $\mathcal{G}(F)$ has as sections over an open set $U$ all families $(s_x)_{x \in U}$ with $s_x \in F_x$, with no continuity condition, and restriction restricts the index set; the Godement unit $F \to \mathcal{G}(F)$ sends a section to its family of germs. The [Godement sheaf](godement-sheaf.md) $\mathcal{G}(F)$ is flasque ([`TopCat.Sheaf.IsFlasque`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Flasque.lean#L68 "TopCat.Sheaf.IsFlasque")): for open sets $V \subseteq U$, every family $(s_x)_{x \in V}$ extends to a family over $U$, for instance by $0$ at the points of $U \setminus V$, so restriction $\mathcal{G}(F)(U) \to \mathcal{G}(F)(V)$ is surjective.

## Sources

- [`MathlibExt.Topology.Sheaves.godementSheaf_isFlasque`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/Godement.lean#L175).
