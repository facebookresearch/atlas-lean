# Discounted reward contribution of one finite path

Let $P$ be a real transition matrix on a state type $S$, $d,r:S\to\mathbb R$ the continuation
factors and rewards, and $s_0$ the initial state. For a natural $k$ and a specified list of
$k$ successive states $s_1,\ldots,s_k$, the contribution is the terminal amount
$(1-d(s_k))r(s_k)$ times the product of $d(s_j)P(s_j,s_{j+1})$ for $0\le j\lt k$.
At $k=0$ the product is one. The expression also makes sense without stochasticity or bounds.

## Sources

- Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1), 8 June 2010, §3, (5), and §4, proof of Lemma 4, (9)–(10); *EPTCS* 25 (2010), 7–21.
