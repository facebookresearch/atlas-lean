# Panel selection instance

Fix a finite pool $N$ of $n$ people and a finite set $F$ of features. A feature may be a value of a category, such as an age group. A *panel selection instance* on $N$ and $F$ consists of a panel size $k \in \mathbb{N}$ and, for each feature $f \in F$, a set $N_f \subseteq N$ of the people having feature $f$ and natural numbers $\ell_f$ and $u_f$ as lower and upper quotas, subject to one requirement: some set $P \subseteq N$ with $|P| = k$ satisfies $\ell_f \le |P \cap N_f| \le u_f$ for every feature $f \in F$. Such a set is a panel of the instance (see [Panel](is-panel.md)), so every instance has at least one panel. The pool and the feature set may be empty, and $k$ may be zero. With no features there are no quota constraints, but a subset of size $k$ is still required.

## Sources

- ATLAS, [Panel selection instances, selection algorithms and leximin optimality](https://github.com/facebookresearch/atlas-lean/blob/5c9277465d97a360f70733c75b6c137c970388b6/library/MathlibExt/GameTheory/SocialChoice/PanelSelection.lean#L74-L86).
- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://www.nature.com/articles/s41586-021-03788-6> (Version of Record), "Algorithmic framework", "Definitions", and Supplementary Information, §2 (not read; unverified).
