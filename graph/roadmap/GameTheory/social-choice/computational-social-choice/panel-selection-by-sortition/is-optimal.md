# Optimal selection algorithm

Fix a finite pool $N$, a finite set $F$ of features and a [Fairness measure](fairness-measure.md) $\Phi$ on $N$ and $F$. The probability allocation of a [Selection algorithm](selection-algorithm.md) $A$ on a [Panel selection instance](panel-instance.md) $I$ is the function $p^A_I : N \to \mathbb{R}$ that maps each person $i$ to the probability that the panel drawn from the output distribution of $A$ on $I$ contains $i$; it is a [Probability allocation](is-probability-allocation.md) of $I$. A selection algorithm $A$ on $N$ and $F$ is *optimal* for $\Phi$ if, for every instance $I$ on $N$ and $F$ and every selection algorithm $B$ on $N$ and $F$,

$$\Phi_I\left(p^B_I\right) \le \Phi_I\left(p^A_I\right),$$

where $-\infty$ lies below every real number.

## Sources

- ATLAS, [Panel selection instances, selection algorithms and leximin optimality](https://github.com/facebookresearch/atlas-lean/blob/5c9277465d97a360f70733c75b6c137c970388b6/library/MathlibExt/GameTheory/SocialChoice/PanelSelection.lean#L163-L195).
- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://www.nature.com/articles/s41586-021-03788-6> (Version of Record), "Algorithmic framework", "Definitions" (not read; unverified).
