# Demaine–Hajiaghayi–Mahini–Zadimoghaddam: the price of anarchy of the sum network creation game

In the unilateral network creation game where each vertex pays α per edge it buys plus the sum of its distances to all other vertices, the price of anarchy is at most 6 for α < (n/2)^{1/2}, constant for α < n^{1−ε}, and 2^{O(√log n)} for every α.

**Theorem (Demaine, Hajiaghayi, Mahini and Zadimoghaddam, 2012).** In the (sum, unilateral) network creation game on $n \ge 2$ players with edge price $\alpha > 0$ (for $n = 1$ the social optimum is $0$ and the ratio is undefined), player $i$ chooses a set $s_i \subseteq \{1, \dots, n\} \setminus \{i\}$ of players to which it buys links; the graph $G_s$ joins $i$ and $j$ if $j \in s_i$ or $i \in s_j$, and player $i$ pays $c_i(s) = \alpha |s_i| + \sum_{j} d_s(i, j)$, where $d_s$ is the hop distance in $G_s$ (infinite for disconnected pairs). The social cost is $c(s) = \sum_i c_i(s)$, and the price of anarchy is the maximum social cost of a pure Nash equilibrium divided by the minimum social cost of any strategy profile. Then, with $\lg = \log_2$:

1. For $\alpha < (n/2)^{1/2}$ the price of anarchy is at most $6$, and for $\alpha < (n/2)^{1/3}$ it is at most $4$.
2. For $\varepsilon \ge 1/\lg n$ and $1 \le \alpha < n^{1-\varepsilon}$, the price of anarchy is at most $4.667 \cdot 3^{\lceil 1/\varepsilon \rceil} + 8$; in particular it is bounded by a constant for $\alpha = O(n^{1-\varepsilon})$ with $\varepsilon > 0$ fixed.
3. For $1 \le \alpha < 12 n \lceil \lg n \rceil$, the price of anarchy is $O(5^{\sqrt{\lg n}} \lg n)$. The source's Theorem 12 states this for $\alpha < 12 n \lg n$; its proof uses only $\alpha/n < Z$ for $Z = 12 \lg n$, connectivity of the equilibrium graph and $Z = O(\lg n)$, so it applies verbatim with $Z = 12 \lceil \lg n \rceil$, which closes the interval $12 n \lg n \le \alpha < 12 n \lceil \lg n \rceil$ left open when $n$ is not a power of two (for example $n = 3$).

Together with the bound $4/3$ of Fabrikant et al. for $\alpha < 2$ (and $1$ for $\alpha < 1$) and the constant bound of Albers et al. for $\alpha \ge 12 n \lceil \lg n \rceil$, item 3 gives a price of anarchy of $2^{O(\sqrt{\lg n})}$ for every $\alpha > 0$ and every $n \ge 2$.

## Expansion

Every bound comes from the depth of breadth-first search trees in an equilibrium graph, which is connected. For $\alpha \ge 2$ a star is a social optimum, of cost at least $\alpha(n-1) + n(n-1)$, and an equilibrium satisfies $c(s) \le 2\alpha(n-1) + n \sum_v d_s(u, v) + (n-1)^2$ for every vertex $u$, a lemma of Albers et al. If the breadth-first search tree rooted at $u$ has depth $d$, then $\sum_v d_s(u, v) \le (n-1)d$, and dividing gives a price of anarchy of at most $\max\{2, d + 1\} = d + 1$.

The depth is bounded through neighborhood growth. In equilibrium every vertex $u$ has more than $n/(2\alpha)$ vertices within distance $2$, since otherwise some vertex at distance $2$ serves more than $\alpha$ vertices and $u$ would buy an edge to it. If more than $n/2$ vertices lie within distance $k$ of $u$, then all vertices lie within distance $2k + 2\alpha/n$, since otherwise a distant vertex would buy an edge to $u$. A region-growing argument with disjoint balls shows that the minimum ball size multiplies by roughly $n/\alpha$ each time the radius is tripled, as long as no ball contains half the vertices. For item 3 with $Z = 12 \lceil \lg n \rceil$: if $n \le Z$ the price of anarchy is at most $n = O(\lg n)$ because a breadth-first search tree has depth less than $n$; otherwise the ball of radius $Z$ around any vertex of the connected equilibrium graph has more than $Z$ vertices, which is the only use of $Z$ in the source's recurrence $a_i = 5 a_{i-1} + 1$, $a_0 = Z$, and $a_j = O(5^j Z) = O(5^j \lg n)$ as before. Solving the resulting recurrences gives depth $5$ for $\alpha < (n/2)^{1/2}$, depth $3$ for $\alpha < (n/2)^{1/3}$, depth $O(3^{\lceil 1/\varepsilon \rceil})$ in item 2 and depth $O(5^{\sqrt{\lg n}} \lg n)$ in item 3.

Key unstated prerequisites needed before this node is ready for formalization:

- The sum network creation game, its pure Nash equilibria, and the convention that disconnected profiles have infinite cost.
- Social optima of the game: the star for $\alpha \ge 2$ and the complete graph for $\alpha \le 2$.
- The bound of Albers et al. on the social cost of an equilibrium in terms of the distance sum from one vertex, and its conversion into the depth bound $d + 1$.
- The neighborhood-growth lemmas and the solution of the recurrences for the radii.

## Depends on

- [Local connection (network creation) game](local-connection-network-creation-game.md)
- [Social optima of the local connection game](social-optima-of-the-local-connection-game.md)

## Proof depends on

- [Local connection (network creation) game](local-connection-network-creation-game.md)
- [Social optima of the local connection game](social-optima-of-the-local-connection-game.md)
- [Social cost of a diameter-d equilibrium is at most 3d times optimal](social-cost-of-a-diameter-d-equilibrium-is-at-most-3d-times-optimal.md)
- [Equilibrium diameter O(√α) and price of anarchy O(√α)](equilibrium-diameter-o-and-price-of-anarchy-o.md)

## Sources

- Erik D. Demaine, MohammadTaghi Hajiaghayi, Hamid Mahini and Morteza Zadimoghaddam, "The price of anarchy in network creation games", *ACM Transactions on Algorithms* 8(2), 2012, 1–13, [https://doi.org/10.1145/2151171.2151176](https://doi.org/10.1145/2151171.2151176) (main theorems for the sum game, stated in the abstract).
- Erik D. Demaine, MohammadTaghi Hajiaghayi, Hamid Mahini and Morteza Zadimoghaddam, "The price of anarchy in network creation games", authors' journal version, [https://erikdemaine.org/papers/NetworkCreation_TALG/paper.pdf](https://erikdemaine.org/papers/NetworkCreation_TALG/paper.pdf) (Section 2 for the model; Lemmas 1–3; Theorems 4 and 5; Lemma 6, Corollaries 7 and 8 and Lemma 9; Theorem 10; Lemma 11 and Theorem 12; Table I for the bounds of Fabrikant et al. and Albers et al.).
