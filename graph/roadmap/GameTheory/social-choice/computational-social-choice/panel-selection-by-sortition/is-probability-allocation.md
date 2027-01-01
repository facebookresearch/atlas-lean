# Probability allocation

Let $I$ be a [Panel selection instance](panel-instance.md) with pool $N$. For a probability distribution $\mathcal{D}$ on the panels of $I$ (see [Panel](is-panel.md)), the *selection probability* of a person $i \in N$ is the probability that a panel drawn from $\mathcal{D}$ contains $i$, that is $\Pr_{P \sim \mathcal{D}}[i \in P]$. A function $p : N \to \mathbb{R}$ is a *probability allocation* of $I$ if some distribution $\mathcal{D}$ on the panels of $I$ realizes all its values at once: $p(i) = \Pr_{P \sim \mathcal{D}}[i \in P]$ for every $i \in N$.

## Sources

- ATLAS, [Panel selection instances, selection algorithms and leximin optimality](https://github.com/facebookresearch/atlas-lean/blob/5c9277465d97a360f70733c75b6c137c970388b6/library/MathlibExt/GameTheory/SocialChoice/PanelSelection.lean#L147-L160).
- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://www.nature.com/articles/s41586-021-03788-6> (Version of Record), "Algorithmic framework", "Definitions", and Supplementary Information, §2 (not read; unverified).
