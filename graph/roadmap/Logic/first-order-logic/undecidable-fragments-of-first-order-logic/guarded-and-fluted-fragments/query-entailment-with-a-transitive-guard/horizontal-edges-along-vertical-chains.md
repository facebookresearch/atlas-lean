# Horizontal edges along vertical chains in models of the snake axiomatization

Let $\mathfrak A$ be a structure over a signature extending $\sigma^+$ such that $P^{\mathfrak A}$ is transitive and $\mathfrak A\models\varphi_{\mathbb S}$, where $\varphi_{\mathbb S}$ is [the snake axiomatization](snake-axiomatization.md). Let $k\ge0$, and let $x_0,\dots,x_k$ and $z_0,\dots,z_k$ be elements of $A$, not necessarily different, such that in $\mathfrak A$

- $H(x_0,z_0)$ and $P(x_0,z_0)$ hold;
- $V(x_{j+1},x_j)$ and $P(x_{j+1},x_j)$ hold for $0\le j<k$;
- $V(z_j,z_{j+1})$ and $P(z_j,z_{j+1})$ hold for $0\le j<k$.

Then $H(x_j,z_j)$ and $P(x_j,z_j)$ hold for $0\le j\le k$. So for every $j$ the unary predicates at $x_j$ and $z_j$ are related as follows:

1. $B(z_j)$ holds if and only if $B(x_j)$ holds, and $E(z_j)$ holds if and only if $E(x_j)$ does not hold.
2. If $E(x_j)$ and $T_0(x_j)$ hold, then $T_2(z_j)$ holds, and $T_0(z_j)$ and $T_1(z_j)$ do not. If $E(x_j)$ holds and $T_0(x_j)$ does not, then none of $T_0(z_j),T_1(z_j),T_2(z_j)$ holds.
3. If $E(x_j)$ does not hold, then $T_i(z_j)$ holds if and only if $T_i(x_j)$ holds, for $i=0,1,2$.

## Depends on

- [The snake axiomatization and grid-closing query](snake-axiomatization.md)

## Proof depends on

None.

## Expansion

The proof is an induction on $j$ with the grid-closing query and the axiom (C2). No further steps need pages.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9), Section 5, Lemma 5.2, p. 97: background, for the one-step extension of a snake embedding.

The statement and its proof are derived here.
