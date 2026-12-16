# Godement Gamma Surjective of is Flasque stage

Let $X$ be a topological space, an object of `TopCat.{u}`, and $F$ a sheaf of abelian groups on $X$ (values in `AddCommGrpCat.{u}`), with stalks $F_x$. Its Godement sheaf $\mathcal{G}(F)$ has as sections over an open set $U$ all families $(s_x)_{x \in U}$ with $s_x \in F_x$, with no continuity condition, and restriction restricts the index set; the Godement unit $F \to \mathcal{G}(F)$ sends a section to its family of germs. The Godement stages are $K_0 = F$ and $K_{n+1} = \mathrm{coker}(K_n \to \mathcal{G}(K_n))$, cokernels in the category of abelian sheaves on $X$, and the $n$-th Godement short complex is $K_n \to \mathcal{G}(K_n) \to K_{n+1}$, the unit followed by the cokernel projection. For every integer $n \ge 0$, if the stage $K_n$ is flasque, then the cokernel projection $\mathcal{G}(K_n) \to K_{n+1}$ is surjective on global sections, $\mathcal{G}(K_n)(X) \to K_{n+1}(X)$.

## Sources

- [`MathlibExt.Topology.Sheaves.godementGammaSurjective_of_isFlasque_stage`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Sheaves/Godement.lean#L238).
