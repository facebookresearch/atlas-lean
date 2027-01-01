# Edge expansion of the spin O(n) model

Let $G=(V,E)$ be a finite simple graph, $n\ge1$, $\beta>0$, $p=1-e^{-2\beta}$, and let $\mu$ be the [spin $O(n)$ model](spin-on-model-on-a-finite-graph.md) on $G$ at inverse temperature $\beta$, with the product $d\sigma$ of the uniform laws on the sphere. For $c\in[-1,1]$ put

$$
w(c)=\frac{e^{-\beta(1-c)}-e^{-2\beta}}{p}\in[0,1],\qquad\text{so that}\qquad e^{\beta c}=e^{\beta}\bigl((1-p)+p\,w(c)\bigr).
$$

For $A\subseteq E$ let $Z_A=\int\prod_{\{u,v\}\in A}w(\langle\sigma_u,\sigma_v\rangle)\,d\sigma$ and let $\nu$ be the probability measure on configurations and edge sets with

$$
\nu(d\sigma,A)\propto p^{|A|}(1-p)^{|E\setminus A|}\prod_{\{u,v\}\in A}w(\langle\sigma_u,\sigma_v\rangle)\,d\sigma .
$$

1. The marginal of $\nu$ on configurations is $\mu$, and its marginal on edge sets is $\pi(A)\propto p^{|A|}(1-p)^{|E\setminus A|}Z_A$, with $Z_A>0$ and $Z_A\ge Z_{A'}$ for $A\subseteq A'$.
2. For distinct vertices $x,y$, $|\rho_{x,y}|\le\pi(x\leftrightarrow y)$, the probability that $x$ and $y$ are joined by a path of edges of $A$. In particular $\rho_{x,y}=0$ if $x$ and $y$ are in different components of $G$.
3. $\pi$ is stochastically dominated by independent bond percolation on $E$ with parameter $p$: $\pi(\mathcal A)\le P_p(\mathcal A)$ for every increasing event $\mathcal A$.

## Depends on

- [Spin O(n) model on a finite graph and on the planar torus](spin-on-model-on-a-finite-graph.md)

## Proof depends on

- [Holley's inequality](../../Probability/correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/holley-stochastically-dominated.md), for item 3
- Fubini's theorem for the product of the uniform laws on the sphere (`MeasureTheory.integral_prod` in Mathlib), for the factorization over the components in item 2

## Expansion

Compare the expansion with the high-temperature expansion of the spin $O(n)$ model in the lecture notes cited below and give the place.

## Sources

- R. Peled and Y. Spinka, *Lectures on the spin and loop $O(n)$ models*, in V. Sidoravicius (ed.), *Sojourns in Probability Theory and Statistical Physics – I*, Springer, 2019, 246–320, <https://doi.org/10.1007/978-981-15-0294-1_10> (not read; unverified): background, for the spin $O(n)$ model at high temperature.
- The three items and their proofs are derived here.
