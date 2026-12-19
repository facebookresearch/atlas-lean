# A bounded colouring decides a formula on distant pairs

Let $\varphi(x, y)$ be a first-order formula with two free variables over the signature of coloured graphs (the adjacency relation, equality and finitely many unary colour predicates). There are numbers $r,t\in\mathbb N$, where $r$ depends only on the quantifier rank of $\varphi$ and $t$ depends only on the signature and the quantifier rank of $\varphi$, with the following property. Every coloured graph $G$ over this signature has a colouring $c\colon V(G)\to\{1,\dots,t\}$ of its vertices such that, for any two vertices $u,v$ at distance greater than $r$ in $G$, whether $G\models\varphi(u,v)$ holds depends only on the pair $(c(u),c(v))$. That is, if $u,v,u',v'$ are vertices with $c(u)=c(u')$, $c(v)=c(v')$, and both $u,v$ and $u',v'$ at distance greater than $r$ in $G$, then $G\models\varphi(u,v)$ if and only if $G\models\varphi(u',v')$.

Distances are taken in the underlying graph of $G$, where the length of a path is its number of edges. Two vertices joined by no path count as being at distance greater than $r$; this is this page's convention, as the source defines distance through shortest paths only. The number $r$ is called the *Gaifman radius* of $\varphi$.

## Depends on

None.

## Proof depends on

- Gaifman's locality theorem for first-order logic (H. Gaifman, 1982, Main Theorem (not read; unverified); see Sources).

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, Section 4, Corollary 4.4 (p. 1557); [full version](https://arxiv.org/abs/2403.15201v2), Section 8.2, Corollary 8.11 (p. 31). Both versions state the corollary without proof, as an immediate consequence of the Main Theorem of H. Gaifman, *On local and non-local properties*, Proceedings of the Herbrand Symposium, Studies in Logic and the Foundations of Mathematics 107, Elsevier, 1982, 105–135 (not read; unverified).
