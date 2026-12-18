# Syntax of CSL with disjoint time windows

Fix a set $\mathrm{AP}$ of atomic propositions. State formulas are the finite expressions generated from atoms $a\in\mathrm{AP}$ by negation and binary conjunction. A path formula is an expression $\Phi_0\,\mathrm{U}^{I_0}\,\Phi_1\cdots\mathrm{U}^{I_{K-1}}\,\Phi_K$, where $K\ge 1$ is an integer, each $\Phi_j$ for $0\le j\le K$ is a state formula, and the intervals $I_k=(a_k,b_k]$ for $0\le k<K$ are pairwise disjoint. Each $a_k$ is nonnegative and rational, and each finite $b_k$ is rational and strictly greater than $a_k$. Only $b_{K-1}$ may be $\infty$, in which case the last interval is $(a_{K-1},\infty)$. A model formula is $\Pr_{\sim c}(\varphi)$, where $\varphi$ is a path formula, $\sim$ is one of $=, <, >$, and $c\in[0,1]\cap\mathbb{Q}$. The case $K=1$ gives binary until.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Xu, J. Mei, J. Guan, Y. Deng, and N. Yu, "Checking continuous stochastic logic against quantum continuous-time Markov chains", Logical Methods in Computer Science 21(4) (2025), doi:10.46298/LMCS-21(4:22)2025, Definition 4.1 and the interval convention immediately following it, pp. 22:15–22:16.
