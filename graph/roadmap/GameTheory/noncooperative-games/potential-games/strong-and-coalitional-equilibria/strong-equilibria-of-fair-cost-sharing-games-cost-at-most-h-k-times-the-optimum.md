# Strong equilibria of fair cost-sharing games cost at most H_k times the optimum

Let $G$ be a [fair connection game](../../atomic-congestion-games-with-affine-delays/atomic-congestion-efficiency/fair-connection-game-on-a-network.md) with $k$ players on a directed graph with finitely many edges, all of nonnegative cost, and let $H_k = \sum_{j=1}^k 1/j$. Every [strong equilibrium](strong-equilibrium-strong-nash-equilibrium-and-k-resilience.md) $s$ of $G$ satisfies $C(s) \le H_k \cdot C(s^*)$ for every profile $s^*$, where $C$ denotes the total cost of the edges in use. Here a strong equilibrium is a profile from which no nonempty coalition of players has a joint deviation lowering the cost of each of its members. Strong equilibria need not exist: the two-player fair connection game on the directed edges $a\colon s_1 \to s_2$, $e\colon s_1 \to m$, $b\colon s_2 \to m$, $c\colon m \to t_1$, $f\colon m \to t_2$ and $d\colon t_1 \to t_2$ of costs $1, 2, 3, 3, 2, 1$, in which one player connects $s_1$ to $t_1$ and the other connects $s_2$ to $t_2$, has no strong equilibrium.

## Sources

- Amir Epstein, Michal Feldman and Yishay Mansour, "Strong Equilibrium in Cost Sharing Connection Games", Games and Economic Behavior 67 (2009), 51–68, Theorem 3.7 (the strong price of anarchy of a fair connection game with $n$ players is at most $H(n)$) and Theorem 3.6 (fair connection games without a strong equilibrium exist; its proof uses the game above, Fig. 1 (a)).
- Tim Roughgarden, "CS364A: Algorithmic Game Theory, Lecture Notes", Stanford University, Fall 2013, 2013.
