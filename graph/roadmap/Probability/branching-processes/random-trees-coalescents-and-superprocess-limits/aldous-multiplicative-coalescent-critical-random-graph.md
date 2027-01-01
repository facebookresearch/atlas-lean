# Aldous's multiplicative coalescent and critical random graphs

Component sizes of the critical Erdős–Rényi graph converge to excursion lengths of a Brownian motion with parabolic drift, and evolve as the multiplicative coalescent.

**Theorem (Aldous).** Let $(U_e)$ be i.i.d. uniform random variables on $[0,1]$ indexed by the unordered pairs $e$ of vertices of $\{1,\dots,n\}$. For $\lambda\in\mathbb R$ put $p_n(\lambda)=\min\bigl(1,\max(0,n^{-1}+\lambda n^{-4/3})\bigr)$ and let $G_n(\lambda)$ be the graph on $\{1,\dots,n\}$ containing the edge $e$ if and only if $U_e\le p_n(\lambda)$; thus each $G_n(\lambda)$ is an Erdős–Rényi graph $G(n,p_n(\lambda))$ and $G_n(\lambda)\subseteq G_n(\lambda')$ for $\lambda\le\lambda'$. Let $\mathbf C^n(\lambda)=(C^n_1\ge C^n_2\ge\cdots)$ be the component sizes of $G_n(\lambda)$ in decreasing order, padded with zeros, and $\ell^2_\downarrow=\{x_1\ge x_2\ge\cdots\ge0:\sum_ix_i^2<\infty\}$ with the $\ell^2$ metric. Let $W^\lambda_t=B_t+\lambda t-t^2/2$ for a standard Brownian motion $B$, and let $\mathbf\gamma(\lambda)$ be the decreasing sequence of lengths of the excursions of $W^\lambda_t-\min_{s\le t}W^\lambda_s$ above zero. Then:

1. for each fixed $\lambda$, $n^{-2/3}\mathbf C^n(\lambda)\xrightarrow{d}\mathbf\gamma(\lambda)$ in $\ell^2_\downarrow$ (this marginal statement does not depend on the coupling);
2. for all $\lambda_1<\dots<\lambda_k$, $\bigl(n^{-2/3}\mathbf C^n(\lambda_j)\bigr)_{j\le k}\xrightarrow{d}\bigl(\mathbf X(\lambda_j)\bigr)_{j\le k}$ in $(\ell^2_\downarrow)^k$, where $(\mathbf X(\lambda))_{\lambda\in\mathbb R}$ is the standard multiplicative coalescent: the Feller process on $\ell^2_\downarrow$ in which each pair of clusters of sizes $x,y$ merges at rate $xy$, with one-dimensional marginals $\mathbf X(\lambda)\overset{d}{=}\mathbf\gamma(\lambda)$.

No single Brownian path realizing the whole evolution is asserted.

## Expansion


The breadth-first walk limit supplies the parabolic drift, and the vague point-process limit matches component starts and sizes to excursion starts and lengths. The label cutoff bounds the chance of missing a component of order $n^{2/3}$, while the exponential graph construction supplies the Feller transition kernel. It remains to control the squared-mass tails, including the aggregate contribution of small components, to obtain convergence in $\ell^2_\downarrow$, and to justify the coupled graph's coalescent time change and the resulting joint convergence at finitely many parameters.

## Depends on

- [Brownian excursion space and excursion point process](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/ito-excursion-point-process.md)
- [Lévy's identity for reflected Brownian motion and local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)
- [Exponential graph construction of the multiplicative coalescent](exponential-graph-construction-of-the-multiplicative-coalescent.md)

## Proof depends on

- [Lévy's identity for reflected Brownian motion and local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)
- [Weak convergence in $C([0,1])$ and $D([0,1])$ via Prokhorov tightness](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/prokhorov-tightness-bridge-c-and-d.md)
- [Brownian limit of the critical random graph breadth-first walk](brownian-limit-of-the-critical-random-graph-breadth-first-walk.md)
- [Vague convergence of critical component start times and sizes](vague-convergence-of-critical-component-start-times-and-sizes.md)
- [Large critical components meet an initial block of labels](large-critical-components-meet-an-initial-block-of-labels.md)
- [Exponential graph construction of the multiplicative coalescent](exponential-graph-construction-of-the-multiplicative-coalescent.md)

## Sources

- D. Aldous, Brownian excursions, critical random graphs and the multiplicative coalescent, Annals of Probability 25 (1997), 812-854, Corollary 2 and Proposition 5, <https://doi.org/10.1214/aop/1024404421>.
