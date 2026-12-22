# Rényi privacy of a client's adaptive local releases

Let $\mathcal X$ be a nonempty record space and let $R,K,d,m$ be positive integers with $m\le R$. Two datasets $D,D'\in\mathcal X^R$ are adjacent if they differ in at most one position. For each $1\le k\le K$, let $q_k:\mathcal X^m\times(\mathbb R^d)^{k-1}\to\mathbb R^d$ be a query such that $h\mapsto q_k(u,h)$ is Borel measurable for each $u\in\mathcal X^m$. At $k=1$ the history is the empty tuple. At step $k$, draw a uniform $m$-element subset of $\{1,\ldots,R\}$, form the tuple $u$ of records at those positions in increasing position order, and release $q_k(u,h)+Z_k$, where $h$ is the tuple of previous releases. The subsets are drawn independently across steps, and the $Z_k$ are independent centered Gaussian vectors of covariance $\sigma_g^2 I_d$, independent of all subsets, with $\sigma_g>0$ and $I_d$ the identity matrix. The subsets themselves are not released.

Fix a Rényi order $\alpha>1$ and a budget $b_\alpha\ge 0$. For every step $k$, fixed history $h$, and ordered adjacent pair $(D,D')$, let $P$ and $Q$ be the respective laws of that step's release when the history is held fixed at $h$ and the subset and noise are freshly drawn. Suppose $D_\alpha(P\|Q)\le b_\alpha$ in every such case, where $D_\alpha(P\|Q)=(\alpha-1)^{-1}\log\int (dP/dQ)^\alpha\,dQ$ if $P$ is absolutely continuous with respect to $Q$, and $+\infty$ otherwise. Then on every ordered adjacent pair, the laws of the full $K$-release transcript have Rényi divergence of order $\alpha$ at most $K b_\alpha$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Noble, A. Bellet, and A. Dieuleveut, "Differentially Private Federated Learning on Heterogeneous Data," AISTATS (2022), PMLR 151, https://proceedings.mlr.press/v151/noble22a.html, Appendix B.4, Step 1 (local adaptive composition).
