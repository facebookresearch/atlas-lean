# Multidimensional Spatial Voting Model

Throughout, $N=\{1,\dots,n\}$ is a finite set of voters and the policy space is $\mathbb{R}^m$ with $m\ge 1$, equipped with the Euclidean inner product $\langle\cdot,\cdot\rangle$ and norm $\lVert\cdot\rVert$.

## Definition

**Euclidean preferences.** Each voter $i$ has an ideal point $x_i\in\mathbb{R}^m$ and the Euclidean preference $\succsim_i$ given by $y\succsim_i z$ iff $\lVert y-x_i\rVert\le\lVert z-x_i\rVert$, with strict part $y\succ_i z$ iff $\lVert y-x_i\rVert<\lVert z-x_i\rVert$. More generally, a spatial preference is an ordering of $\mathbb{R}^m$ represented by a continuous utility function; Euclidean preferences are the leading case.

**Majority relation.** The strict majority relation $P$ on $\mathbb{R}^m$ is defined by

$$y\,P\,z\iff\big\lvert\{i\in N : y\succ_i z\}\big\rvert>\tfrac{n}{2}.$$

The *win set* of $z$ is $W(z)=\{y\in\mathbb{R}^m : y\,P\,z\}$.

**Majority core.** A point $x^{\ast}\in\mathbb{R}^m$ is a *majority core point* (a Condorcet point) if $W(x^{\ast})=\varnothing$, that is, no point is strictly preferred to $x^{\ast}$ by a strict majority of voters. The *majority core* is the set of such points.

**Agendas.** A finite sequence $z_0,z_1,\dots,z_k$ in $\mathbb{R}^m$ is a *majority agenda path* from $z_0$ to $z_k$ if $z_j\,P\,z_{j-1}$ for every $j\in\{1,\dots,k\}$; each step is a proposal that defeats the current status quo by a strict majority.

**Linear preferences.** For $m\ge 2$, each unit vector $p\in S^{m-1}=\{p\in\mathbb{R}^m : \lVert p\rVert=1\}$ determines the linear preference $\succsim_p$ on $\mathbb{R}^m$ given by $y\succsim_p z$ iff $\langle p,y\rangle\ge\langle p,z\rangle$. Distinct unit vectors give distinct preferences, so the space of linear preferences is identified with the sphere $S^{m-1}$ with its usual topology. An *aggregation rule* for $n$ voters is a map $F\colon(S^{m-1})^n\to S^{m-1}$. It is

- *continuous* if it is continuous for the product topology;
- *anonymous* if $F(p_{\sigma(1)},\dots,p_{\sigma(n)})=F(p_1,\dots,p_n)$ for every permutation $\sigma$ of $N$;
- *respectful of unanimity* if $F(p,\dots,p)=p$ for every $p\in S^{m-1}$.

## Depends on

None beyond Euclidean space, its inner product and topology, and orderings.

## Sources

- Richard D. McKelvey, "Intransitivities in multidimensional voting models and some implications for agenda control", *Journal of Economic Theory* 12(3):472–482, 1976, [doi:10.1016/0022-0531(76)90040-5](https://doi.org/10.1016/0022-0531(76)90040-5).
- Norman Schofield, "Instability of Simple Dynamic Games", *The Review of Economic Studies* 45(3):575–594, 1978, [doi:10.2307/2297259](https://doi.org/10.2307/2297259).
- Graciela Chichilnisky, "Social Aggregation Rules and Continuity", *The Quarterly Journal of Economics* 97(2):337–352, 1982, [doi:10.2307/1880762](https://doi.org/10.2307/1880762).
