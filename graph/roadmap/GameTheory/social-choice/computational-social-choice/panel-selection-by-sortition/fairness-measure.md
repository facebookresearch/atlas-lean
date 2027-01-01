# Fairness measure

Fix a finite pool $N$ and a finite set $F$ of features. A *fairness measure* $\Phi$ on $N$ and $F$ assigns to every [Panel selection instance](panel-instance.md) $I$ on $N$ and $F$ a function $\Phi_I$ from the attainable probability allocations of $I$ (see [Probability allocation](is-probability-allocation.md)) to $\mathbb{R} \cup \{-\infty\}$, where $-\infty$ lies below every real number; a larger value of $\Phi_I$ is preferred.

## Sources

- ATLAS, [Panel selection instances, selection algorithms and leximin optimality](https://github.com/facebookresearch/atlas-lean/blob/5c9277465d97a360f70733c75b6c137c970388b6/library/MathlibExt/GameTheory/SocialChoice/PanelSelection.lean#L180-L182).
- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://www.nature.com/articles/s41586-021-03788-6> (Version of Record), "Algorithmic framework", "Definitions", and Supplementary Information, §§2 and 9 (not read; unverified).
