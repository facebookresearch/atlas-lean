# Best-response step of the networked coordination game

Let $G$ be a simple graph in which every vertex has finitely many neighbours, let $q$ be a real number and let $S$ be a set of vertices, the current adopters of $B$. The *best-response step* sends $S$ to

$$
h_q(S) = \{v : q \deg(v) \le |N(v) \cap S|\},
$$

where $N(v)$ is the set of neighbours of $v$. These are the vertices at which $B$ is a [best response](../is-best-response-true-iff.md) in the [networked coordination game](networked-coordination-game.md) when exactly the vertices in $S$ play $B$. Ties count as adoption. A vertex of $S$ need not belong to $h_q(S)$.

## Sources

- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 24, pp. 613–632, §2.
