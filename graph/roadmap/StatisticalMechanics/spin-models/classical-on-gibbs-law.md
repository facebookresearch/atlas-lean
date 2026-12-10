# The finite planar classical O(n) Gibbs law

Let $n\ge1$ be an integer and let $G=(V(G),E(G))$ be a finite subgraph of the square lattice $\mathbb Z^2$, whose edges join vertices at distance $1$. Given non-negative coupling constants $J=(J_{\{u,v\}})_{\{u,v\}\in E(G)}$, the *spin $O(n)$ model on $G$ with coupling constants $J$* is the probability measure on $(\mathbb S^{n-1})^{V(G)}$ given by

$$
d\mu_{G,n,J}(\sigma)=\frac{1}{Z_{G,n,J}}\exp\Big[\sum_{\{u,v\}\in E(G)}J_{\{u,v\}}\langle\sigma_u,\sigma_v\rangle\Big]\,d\sigma,
$$

where $\langle\cdot,\cdot\rangle$ is the standard inner product of $\mathbb R^n$, $d\sigma$ is the uniform probability measure on $(\mathbb S^{n-1})^{V(G)}$ and $Z_{G,n,J}$ normalizes $\mu_{G,n,J}$ to a probability measure. The *correlation* of two vertices $x,y\in V(G)$ is $\rho_{x,y}=\mathbb E\langle\sigma_x,\sigma_y\rangle$, for $\sigma$ drawn from $\mu_{G,n,J}$.

## Remarks

**The source's version.** Peled and Spinka define the model with general couplings: "Let $N\geq 1$ be an integer and let $J=(J_{\{i,j\}})_{1\leq i<j\leq N}$ be non-negative real numbers. The spin $O(n)$ model with coupling constants $J$ is the probability measure on $(\mathbb{S}^{n-1})^{N}$ defined by" $d\mu_{n,J}(\sigma):=\frac{1}{Z^{\text{spin}}_{n,J}}\exp\left[\sum_{1\leq i<j\leq N}J_{\{i,j\}}\left\langle\sigma_{i},\sigma_{j}\right\rangle\right]d\sigma$, "where, as before, $d\sigma$ is the uniform probability measure on $(\mathbb{S}^{n-1})^{N}$, $Z^{\text{spin}}_{n,J}$ is chosen to normalize $\mu_{n,J}$ to be a probability measure" (Section 2.3, (9)). They add: "When we speak about the spin $O(n)$ model on a finite graph $G=(V(G),E(G))$ with coupling constants $J=(J_{\{u,v\}})_{\{u,v\}\in E(G)}$, it should be understood that $N=|V(G)|$, that the vertex-set $V(G)$ is identified with $\{1,\ldots,N\}$ and that $J_{\{i,j\}}=0$ for $\{i,j\}\notin E(G)$." (Section 2.3). The page takes $G$ to be a finite subgraph of the square lattice.

## Sources

- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", in V. Sidoravicius (ed.), *Sojourns in Probability Theory and Statistical Physics – I*, Springer Proceedings in Mathematics & Statistics, Springer, Singapore (2019), 246–320. <https://doi.org/10.1007/978-981-15-0294-1_10>. The published version of the preprint cited next. Locators and quotations are those of arXiv:1708.00058v3.
- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", arXiv:1708.00058v3 (2019): Section 2.1 (the spin $O(n)$ model on a finite graph, (1)) and Section 2.3 (the correlations, coupling constants and (9)). <https://arxiv.org/abs/1708.00058v3>
