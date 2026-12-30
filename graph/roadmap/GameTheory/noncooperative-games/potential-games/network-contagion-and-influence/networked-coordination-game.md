# Networked coordination game on a locally finite graph

Let $G$ be a simple graph in which every vertex has finitely many neighbours, and let $q$ be a real number. The *networked coordination game* on $G$ with parameter $q$ is the [strategic game](../../../not-yet-classified/part-02/strategic-game/strategic-game.md) whose players are the vertices, each with the two strategies $A$ and $B$. A vertex plays the same strategy against all its neighbours and adds up the payoffs: a neighbour with the same strategy contributes $q$ when both play $A$ and $1 - q$ when both play $B$, and a neighbour with the other strategy contributes $0$. So if $m$ is the number of neighbours of $v$ that play $B$, the payoff of $v$ is

$$
q\,(\deg(v) - m) \ \text{ if $v$ plays $A$}, \qquad (1 - q)\,m \ \text{ if $v$ plays $B$}.
$$

The usual normalization is $0 \le q \le 1$, but the definition allows every real $q$.

## Sources

- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 24, pp. 613–632, §2.
- Stephen Morris, ["Contagion"](https://doi.org/10.1111/1467-937X.00121), Review of Economic Studies 67(1), 2000, pp. 57–78.
