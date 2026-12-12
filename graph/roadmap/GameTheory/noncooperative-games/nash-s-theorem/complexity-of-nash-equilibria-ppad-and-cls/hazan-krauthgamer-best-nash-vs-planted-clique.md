# Hazan–Krauthgamer: approximating the best Nash equilibrium is as hard as finding a planted clique

If a polynomial-time algorithm found, in every two-player game, an approximate Nash equilibrium whose social welfare is close to the best equilibrium welfare, then a planted clique of size $\hat c \log n$ in a random graph could be recovered in randomized polynomial time.

**Theorem (Hazan and Krauthgamer, 2011).** A two-player game is given by payoff matrices $R, C \in [0, 1]^{n \times n}$; a pair $(x, y)$ of mixed strategies is an *$\varepsilon$-equilibrium* if $e_i^{\mathsf T} R y \le x^{\mathsf T} R y + \varepsilon$ and $x^{\mathsf T} C e_j \le x^{\mathsf T} C y + \varepsilon$ for all pure strategies $i, j$, and its *social welfare* is $x^{\mathsf T} R y + x^{\mathsf T} C y$. In the *hidden clique problem* with parameter $k = k(n)$, the input is a graph drawn from $G_{n,1/2,k}$: a random graph $G(n, 1/2)$ in which a clique is planted on a set of $k$ vertices that is unknown to the algorithm (adversarial, but independent of the random graph); the goal is to recover the planted clique. Logarithms are to base $2$, and $k$ is treated as an integer. Then (Theorem 1.1) there are absolute constants $\hat\varepsilon, \hat c > 0$ such that the following holds: if there is a polynomial-time algorithm that, given any two-player game with payoffs in $[0, 1]$, outputs an $\hat\varepsilon$-equilibrium whose social welfare is at least the maximum social welfare of a Nash equilibrium of the game minus $\hat\varepsilon$, then there is a randomized polynomial-time algorithm that, for $k = \hat c \log n$, recovers the planted clique with high probability, that is, with probability at least $1 - n^{-\Omega(1)}$ over the input and its own coins. The hardness already holds for symmetric games ($C = R^{\mathsf T}$).

## Expansion

The reduction builds from the input graph a symmetric $N \times N$ game with $N = n^{c_1}$: the upper left $n \times n$ block of both payoff matrices is the adjacency matrix $A$ of the graph with self-loops added, the lower right block is zero, and the remaining blocks are a random $(N - n) \times n$ matrix $B$ and its negative, so that outside the $A$-block the game is zero-sum (Section 3). Following an idea of Feder, Nazerzadeh and Saberi, the random blocks destroy all approximate equilibria of support size $O(\log n)$, so that every high-welfare approximate equilibrium must spread over a large dense subgraph. By a bilinear analogue of the Motzkin–Straus theorem (Lemma 5.2), the strategies of such an equilibrium put most of their mass on a vertex set that induces a dense subgraph; completeness is witnessed by the uniform strategy on the planted clique. From a dense subgraph of size about $100 \log n$ a clique of that size is extracted with high probability, and Lemma 2.1 shows that an algorithm that finds a clique of size $100 \log n$ whenever $k \ge c_1 \log n$ yields one that recovers the planted clique whenever $k \ge c_0 \log n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Approximate Nash equilibria of two-player games with additive error and payoffs in a bounded interval, and their social welfare.
- The planted clique distribution $G_{n,1/2,k}$ and the reduction of planted-clique recovery to finding a clique of size $100 \log n$ (Lemma 2.1).
- The Motzkin–Straus theorem on the quadratic form of a graph's adjacency matrix over the simplex, and its bilinear analogue for approximate equilibria (Lemma 5.2).
- Concentration bounds for the random block $B$ that rule out approximate equilibria of small support.

## Depends on

- [Nash's theorem](../exists-is-mixed-nash.md)

## Proof depends on

- [Nash's theorem](../exists-is-mixed-nash.md)

## Sources

- Elad Hazan and Robert Krauthgamer, "How hard is it to approximate the best Nash equilibrium?", *SIAM Journal on Computing* 40(1), 2011, 79–91, [https://doi.org/10.1137/090766991](https://doi.org/10.1137/090766991) (Theorem 1.1; Section 2 for the definitions and Lemma 2.1; Section 3 for the construction; Lemma 5.2).
