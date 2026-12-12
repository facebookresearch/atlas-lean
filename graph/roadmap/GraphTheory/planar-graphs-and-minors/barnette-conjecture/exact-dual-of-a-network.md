# Exact dual of a network

Let $N$ be an [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$. Its **gradient** is the linear map $\nabla_N\colon\mathbb R^V\to\mathbb R^E$ with $(\nabla_Nf)(e)=f(\mathrm{head}\,e)-f(\mathrm{tail}\,e)$, and its **boundary** is the linear map $\partial_N\colon\mathbb R^E\to\mathbb R^V$ with

$$(\partial_Nx)(v)=\sum_{e\in E}\Bigl([\mathrm{head}\,e=v]\,x_e-[\mathrm{tail}\,e=v]\,x_e\Bigr),$$

where $[\,\cdot\,]$ is $1$ if the condition holds and $0$ otherwise, so that a loop contributes $0$.

Let $D$ be a second oriented finite network, with vertex set $F$ and the same edge set $E$. The network $D$ is an **exact dual** of $N$ when:

1. the underlying graph $\Gamma(N)$ is connected;
2. the underlying graph $\Gamma(D)$ is connected;
3. $\ker\partial_N=\operatorname{range}\nabla_D$ in $\mathbb R^E$;
4. $\ker\partial_D=\operatorname{range}\nabla_N$ in $\mathbb R^E$.

## Depends on

- [Oriented finite network](oriented-finite-network.md)

## Sources

- [`Network.gradient`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Network.lean#L29-L33), [`Network.boundary`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Network.lean#L81) and its formula [`boundary_apply`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Network.lean#L84-L86): the two linear maps.
- [`Network.Duality`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Network.lean#L164-L168): the four conditions.
