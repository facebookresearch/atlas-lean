# A tracial bound for compressed losing-answer products

**Lemma 5.10 (Harris).** There are absolute constants $K,L>0$ for which the following estimate holds. Consider a synchronous game $\mathcal G=(I,O,\lambda)$ with questions $I=\{1,\ldots,n\}$ and answers $O=\{1,\ldots,m\}$, where $n\ge2$ and $m\ge3$. Its rule $\lambda:O^2\times I^2\to\{0,1\}$ rejects distinct answers to equal questions. Write

$$
D=\{(a,b,x,y)\in O^2\times I^2:\lambda(a,b,x,y)=0\}.
$$

In the [associated graph](synchronous-game-coloring-graph.md) $G_\lambda$, write $A,B,C$ for the vertices of the control triangle, $\widehat v(a,x)$ for the vertex of answer $a$ to question $x$, and $E(G_\lambda)$ for the set of undirected edges.

Let $M$ be a von Neumann algebra with faithful normal tracial state $\tau$, and put $\|X\|_2=\tau(X^*X)^{1/2}$ for $X\in M$. At each vertex $u$ take three pairwise orthogonal projections $P_{1,u},P_{2,u},P_{3,u}$ in $M$ with sum $1$. For every pair of vertices $u,v$, suppose that

$$
p(c,d\mid u,v)=\tau(P_{c,u}P_{d,v})
$$

depends on the colors $c,d\in\{1,2,3\}$ only through whether $c=d$. Let $\delta>0$ and suppose $p$ wins the [3-coloring game](synchronous-values-of-the-3-coloring-game.md) with probability at least $1-\delta$ when the questions are uniform over ordered adjacent pairs.

Let $\Sigma$ consist of the six permutations of $(1,2,3)$. For $\sigma=(i,j,k)\in\Sigma$, $a\in O$ and $x\in I$, set

$$
S_\sigma=P_{i,A}P_{j,B}P_{k,C}P_{j,B}P_{i,A},\qquad
T_{a,x,\sigma}=S_\sigma P_{i,\widehat v(a,x)}S_\sigma.
$$

Then

$$
\sum_{(a,b,x,y)\in D}\sum_{\sigma,\rho\in\Sigma}\|T_{a,x,\sigma}T_{b,y,\rho}\|_2\le (K|D|+L)|E(G_\lambda)|\delta^{1/4}.
$$

## Depends on

- [The 3-coloring graph associated with a synchronous game](synchronous-game-coloring-graph.md)
- [Synchronous values of the 3-coloring game](synchronous-values-of-the-3-coloring-game.md)
- [Tracial von Neumann algebras](../entangled-constraint-satisfaction-games/tracial-von-neumann-algebras.md)

## Proof depends on

- [A tracial edge-loss bound for color-symmetric strategies](color-symmetric-edge-loss-bound.md)

## Expansion

- Bounds on the idempotence defects of the control-triangle compressions and on products of compressions for distinct color permutations (Lemma 5.2).
- Bounds for losing-answer products at a common permutation (Lemma 5.7(2)).
- Supporting estimates in Propositions 2.1–2.5, 5.1 and 5.3 and Lemmas 5.4–5.6.

## Sources

- Samuel J. Harris, "Approximate quantum 3-colorings of graphs and the quantum Max 3-Cut problem", *Communications in Mathematical Physics* 407(5):91, 2026, doi:[10.1007/s00220-026-05585-6](https://doi.org/10.1007/s00220-026-05585-6). Numbering of the version read, arXiv:2412.19405v1: Theorem 6.3, Theorem 5.13 and Section 6.
