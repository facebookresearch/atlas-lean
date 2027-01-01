# Spin O(n) model with coupling constants on a finite graph

Let $n\ge1$, let $G=(V,E)$ be a finite simple graph, and let $J=(J_e)_{e\in E}$ be real numbers, the *coupling constants*. The **spin $O(n)$ model on $G$ with coupling constants $J$** is the probability measure on the configurations $\sigma\colon V\to\mathbb S^{n-1}$ given by

$$
d\mu_{G,n,J}(\sigma)=\frac1{Z_{G,n,J}}\exp\Bigl[\sum_{\{u,v\}\in E}J_{\{u,v\}}\langle\sigma_u,\sigma_v\rangle\Bigr]\,d\sigma ,
$$

where $\langle\cdot,\cdot\rangle$ is the inner product of $\mathbb R^n$, $d\sigma$ is the product over $V$ of the uniform probability measures on $\mathbb S^{n-1}$, and $Z_{G,n,J}$ is the normalizing constant. For $n=1$ the sphere is $\{-1,1\}$ with equal weights. The exponent is a bounded continuous function, so $0<Z_{G,n,J}<\infty$. The model is *ferromagnetic* if $J_e\ge0$ for all $e\in E$. The *correlation* of two vertices $x,y$ is $\rho_{x,y}=\mathbb E\langle\sigma_x,\sigma_y\rangle$.

An edge with the constant $0$ can be left out without changing the measure. So one can also take a constant for every pair of vertices. If a graph has several edges between $u$ and $v$, the constants of these edges are added.

These models are special cases:

- If $J_e=\beta\ge0$ for all $e\in E$, this is the [spin $O(n)$ model on $G$ at inverse temperature $\beta$](../../spin-models/spin-on-model-on-a-finite-graph.md), for example on the planar torus $\mathbb T_L^2$. If the opposite steps in one coordinate of $\mathbb T_1^2$ were counted as two edges, the constants would be $2\beta$ in the place of $\beta$; for $L\ge2$ the two steps lead to different vertices.
- If $G$ is a finite subgraph of the square lattice and all $J_e\ge0$, this is [the finite planar classical $O(n)$ Gibbs law](../../spin-models/classical-on-gibbs-law.md).
- If $n=2$ and $\sigma_v=(\cos\theta_v,\sin\theta_v)$, the density is proportional to $\exp\bigl(\sum J_{\{u,v\}}\cos(\theta_u-\theta_v)\bigr)$. This is the XY model on $G$, as on the page on [plane rotators](plane-rotator-correlations-increase-with-the-couplings.md) for $J\ge0$.

## Depends on

- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)

## Proof depends on

None.

## Related results

- [Long-range order of O(n) spins with couplings bounded below](long-range-order-for-couplings-bounded-below.md), for this model on tori of dimension at least $3$

## Expansion

Compare the definition with the place cited below, where the coupling constants are nonnegative.

## Sources

- R. Peled and Y. Spinka, "Lectures on the spin and loop $O(n)$ models", in V. Sidoravicius (ed.), *Sojourns in Probability Theory and Statistical Physics – I*, Springer (2019), 246–320, <https://doi.org/10.1007/978-981-15-0294-1_10>, Section 2.3, (9), in the numbering of arXiv:1708.00058v3 (not read; unverified), for nonnegative constants. The form with real constants is chosen here.
