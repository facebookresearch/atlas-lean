# Consistency of a substitution on a pattern is characterized by loops

A combinatorial substitution is consistent on a covered pattern exactly when every loop of starting patterns inside the pattern has image vector zero, and it suffices to check the loops that do not cross themselves.

Let $\sigma$ be a $d$-dimensional [combinatorial substitution](combinatorial-substitutions-and-consistency.md) on an alphabet $\mathcal{A}$, with its starting patterns $\mathcal{C}_\sigma$, rule vectors $\sigma_{\mathrm{rule}}$, $\mathcal{C}_\sigma$-paths and image vectors $\mathbf{w}_\sigma$ as defined there. A *$\mathcal{C}_\sigma$-loop* is a $\mathcal{C}_\sigma$-path $\gamma = (c_1, \dots, c_n)$ with $c_n = c_1$, and its image vector is $\mathbf{w}_\sigma(\gamma) = \sum_{i=1}^{n-1} \sigma_{\mathrm{rule}}(c_i, c_{i+1})$. The loop is *simple* if the cells $c_1, \dots, c_{n-1}$ are pairwise distinct, and it is a loop *of* a pattern $P$ if all its cells lie in $P$.

**Lemma.** Let $P$ be a $\mathcal{C}_\sigma$-covered pattern. The following are equivalent:

1. $\sigma$ is consistent on $P$;
2. $\mathbf{w}_\sigma(\gamma) = 0$ for every $\mathcal{C}_\sigma$-loop $\gamma$ of $P$;
3. $\mathbf{w}_\sigma(\gamma) = 0$ for every simple $\mathcal{C}_\sigma$-loop $\gamma$ of $P$.

A single cell is a simple loop with image vector $0$, and so is every loop $(c, c', c)$ along one starting pattern, since $\sigma_{\mathrm{rule}}(c', c) = -\sigma_{\mathrm{rule}}(c, c')$.

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, "Consistency of multidimensional combinatorial substitutions", *Theoretical Computer Science* 454:178–188, 2012, doi:[10.1016/j.tcs.2012.03.050](https://doi.org/10.1016/j.tcs.2012.03.050); read in arXiv:1112.1841v2 ([arXiv](https://arxiv.org/abs/1112.1841v2)), whose numbering is used: Proposition 2.2 with its proof (Section 2.4, p. 4), for a pattern on which consistency is defined, that is, a $\mathcal{C}_\sigma$-covered one; loops and simple loops as defined in Section 2.3 (p. 3).
