# Panel

Let $I$ be a [Panel selection instance](panel-instance.md) with pool $N$, features $F$, panel size $k$, and, for each feature $f \in F$, the set $N_f \subseteq N$ of people having $f$ and the quotas $\ell_f$ and $u_f$. A *panel* of $I$ is a set $P \subseteq N$ with $|P| = k$ that is *quota-compliant*: for every $f \in F$, the number of its members with feature $f$ satisfies $\ell_f \le |P \cap N_f| \le u_f$. Every instance has at least one panel, as the definition of an instance requires.

## Sources

- ATLAS, [Panel selection instances, selection algorithms and leximin optimality](https://github.com/facebookresearch/atlas-lean/blob/5c9277465d97a360f70733c75b6c137c970388b6/library/MathlibExt/GameTheory/SocialChoice/PanelSelection.lean#L100-L112).
- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://www.nature.com/articles/s41586-021-03788-6> (Version of Record), "Algorithmic framework", "Definitions", and Supplementary Information, §2 (not read; unverified).
