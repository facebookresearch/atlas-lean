# Selection algorithm

Fix a finite pool $N$ and a finite set $F$ of features. A *selection algorithm* on $N$ and $F$ is represented by its output distributions: it assigns to every [Panel selection instance](panel-instance.md) $I$ on $N$ and $F$ a probability distribution $\mathcal{D}_I$ on the set of panels of $I$ (see [Panel](is-panel.md)), the distribution of the random panel the algorithm outputs on $I$. Two algorithms with the same output distributions on every instance are the same selection algorithm here.

## Sources

- ATLAS, [Panel selection instances, selection algorithms and leximin optimality](https://github.com/facebookresearch/atlas-lean/blob/5c9277465d97a360f70733c75b6c137c970388b6/library/MathlibExt/GameTheory/SocialChoice/PanelSelection.lean#L135-L137).
- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://www.nature.com/articles/s41586-021-03788-6> (Version of Record), "Algorithmic framework", "Definitions", and Supplementary Information, §2 (not read; unverified).
