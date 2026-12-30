# The next point of a snake embedding has the right labels and edges

Let $\mathfrak A$ be a structure over a signature extending $\sigma^+$ such that $P^{\mathfrak A}$ is transitive and $\mathfrak A\models\varphi_{\mathbb S}$, where $\varphi_{\mathbb S}$ is [the snake axiomatization](snake-axiomatization.md). Let $(N,M)\in\mathbb S_\infty$, and let $(N',M')$ be its immediate successor in the [snake ordering](snake-structures.md). Let $\mathfrak f:\mathbb S_{(N,M)}\to A$ be a homomorphism from the initial segment $\mathfrak S_{(N,M)}$ into the $\sigma$-reduct of $\mathfrak A$ that preserves satisfaction and dissatisfaction of the predicates $B,T_0,T_1,T_2,E$. Let $a=\mathfrak f(N,M)$, and let $b\in A$ be an element with $P(a,b)$ and with

- $H(a,b)$, if $(N,M)$ is a final pair;
- $V(a,b)$, if $(N,M)$ is not a final pair.

Then:

1. For every $U\in\{B,T_0,T_1,T_2,E\}$, $b\in U^{\mathfrak A}$ if and only if $(N',M')\in U^{\mathfrak S_\infty}$.
2. If $(N'-1,M')\in\mathbb S_\infty$, then $(N'-1,M')\in\mathbb S_{(N,M)}$ and $H(\mathfrak f(N'-1,M'),b)$ holds.
3. $P(\mathfrak f(n,m),b)$ holds for all $(n,m)\in\mathbb S_{(N,M)}$.

## Depends on

- [Snake structures](snake-structures.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)

## Proof depends on

- [Horizontal edges along vertical chains in models of the snake axiomatization](horizontal-edges-along-vertical-chains.md)

## Expansion

The proof treats the four kinds of steps of the snake ordering one by one. No further steps need pages.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9), Section 5, Lemma 5.2, p. 97: background, for the one-step extension of a snake embedding.

The statement and its proof are derived here.
