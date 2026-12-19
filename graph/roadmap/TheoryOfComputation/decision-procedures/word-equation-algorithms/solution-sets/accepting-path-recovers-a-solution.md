# An accepting path recovers a solution

Let $V_0\xrightarrow{h_1}V_1\to\cdots\xrightarrow{h_t}V_t$ be a path in the extended-equation graph $\mathcal G_F$ from an initial vertex with word $W_{\mathrm{init}}$ to a final vertex with word $W'$. Write $h=h_1\circ\cdots\circ h_t$, applying the last label first. Then the initial vertex has a solution $(\mathrm{id},\sigma)$ for which

$$
\sigma(W_{\mathrm{init}})=h(W').
$$

For the selected variables $X_1,\ldots,X_k$, let $u_1,\ldots,u_k$ be the first $k$ marker-delimited fields of $W'$. Each $u_i$ is marker-free. For this same solution,

$$
h(u_1\#\cdots\#u_k)=\sigma(X_1)\#\cdots\#\sigma(X_k).
$$

## Depends on

- [The initial equation with protected variables](initial-equation-with-protected-variables.md)
- [The extended-equation graph and its finite control](extended-equation-graph-and-finite-control.md)

## Proof depends on

- [Transporting solutions across an equation-graph arc](solution-transport-across-an-arc.md)

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), Proposition 3 (§3.7), with the backward path argument of Proposition 1 (§2.6).
