# Leximin-optimal allocation

For a function $p : N \to \mathbb{R}$ on a finite pool $N$, let $\operatorname{sort}(p)$ be the list of the values $p(i)$, one for each person $i \in N$, in nondecreasing order, repetitions kept; it has $|N|$ entries and is empty for an empty pool. For another function $q : N \to \mathbb{R}$, the *leximin order* puts $q$ below or equal to $p$ when $\operatorname{sort}(q) = \operatorname{sort}(p)$, or when $\operatorname{sort}(q)$ precedes $\operatorname{sort}(p)$ in strict lexicographic order: at the first position where the two lists differ, the entry of $\operatorname{sort}(q)$ is smaller. Let $I$ be a [Panel selection instance](panel-instance.md) with pool $N$. A function $p : N \to \mathbb{R}$ is *leximin-optimal* for $I$ if $p$ is a [Probability allocation](is-probability-allocation.md) of $I$ and every probability allocation $q$ of $I$ lies below or equal to $p$ in the leximin order.

## Sources

- ATLAS, [Panel selection instances, selection algorithms and leximin optimality](https://github.com/facebookresearch/atlas-lean/blob/5c9277465d97a360f70733c75b6c137c970388b6/library/MathlibExt/GameTheory/SocialChoice/PanelSelection.lean#L206-L231).
- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://www.nature.com/articles/s41586-021-03788-6> (Version of Record), "Deployable selection algorithm" and Supplementary Information, §9 (not read; unverified).
