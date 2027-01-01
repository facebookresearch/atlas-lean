# Near-edge resolvent bound for the planar Anderson–Bernoulli model

**Theorem (Ding–Smart, Theorem 1.4).** Let $Q=(a+[0,L)^2)\cap\mathbb Z^2$, where $a\in\mathbb Z^2$ and $L=2^n$ for an integer $n\ge0$. Let the $V_x$ be independent with $\mathbb P(V_x=0)=\mathbb P(V_x=1)=1/2$. The unit-coupling Hamiltonian $H_Q$ on $\ell^2(Q)$ is given by $(H_Qu)(x)=(4+V_x)u(x)-\sum_{y:\,|x-y|=1}u(y)$ for $x\in Q$, with $u$ extended by zero outside $Q$.

For every $0<\gamma<1/2$ there are $\alpha>1$ and $0<\varepsilon<1$ such that, for each such square with $L\ge\alpha$ and each fixed energy $\bar\lambda\in[0,\varepsilon]$, the following event has probability at least $1-L^{-\gamma}$: $H_Q-\bar\lambda I$ is invertible, and in the site basis its inverse satisfies

$$
\left|(H_Q-\bar\lambda I)^{-1}(x,y)\right|\le \exp\!\left(L^{1-\varepsilon}-\varepsilon|x-y|\right)\qquad\text{for all }x,y\in Q.
$$

## Proof depends on

- [Quantitative unique continuation with frozen Bernoulli sites](quantitative-unique-continuation-with-frozen-bernoulli-sites.md)

## Sources

- J. Ding and C. K. Smart, *Localization near the edge for the Anderson Bernoulli model on the two dimensional lattice*, arXiv:1809.09041v3 (2019), §1.1, p. 1 (operator); §1.3, Theorem 1.4, p. 3 (resolvent estimate); §1.4, pp. 3–4 (role of conditional unique continuation). <https://arxiv.org/abs/1809.09041v3>
