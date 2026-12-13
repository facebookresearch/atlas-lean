# Bounding flip-width by cop-width

Let $G$ be a finite simple graph and $r\in\mathbb N\cup\{\infty\}$, with $0\in\mathbb N$. If $k$ cops can win the radius-$r$ Cops and Robber game on $G$, then $\mathrm{fw}_r(G)\le k+2^k$. In particular, writing $\operatorname{copwidth}_r(G)$ for the least such $k$, the bound is

$$
\mathrm{fw}_r(G)\le \operatorname{copwidth}_r(G)+2^{\operatorname{copwidth}_r(G)}.
$$

Here the cops move by helicopter. The robber sees their announced destinations and may stay put or traverse a path of length at most $r$ before the cops land. The path must avoid the cops who remain on the ground. The cops win by landing on the robber's vertex.

## Proof

Follow the winning cop strategy. Whenever the cops announce a set $S$ of destinations and stationary positions, announce the flip of $G$ that isolates $S$. Since $|S|\le k$, this uses at most $k+2^k$ parts. Until capture, every runner move is a legal robber move: the previous flip has already removed every edge incident to the previous cop positions, including those of the cops who stay put. If the simulated cops catch the robber, the runner's endpoint lies in $S$ and is isolated in the newly announced graph.

## Depends on

- [Flip-width](flip-width.md)

## Proof depends on

- [Isolating vertices by a flip](flip-width-isolating-vertices.md)

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), Definition 4.1 (cop-width), Definition 5.2 (flip-width), and Lemma 5.5, inequality (3) and its proof.
