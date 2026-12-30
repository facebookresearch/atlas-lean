# Progressive best-response step

Let $G$ be a simple graph in which every vertex has finitely many neighbours, let $q$ be a real number and let $S$ be a set of vertices. The *progressive step* keeps the current adopters and adds the vertices of the [best-response step](best-response-step.md):

$$
\bar h_q(S) = S \cup h_q(S) = S \cup \{v : q \deg(v) \le |N(v) \cap S|\},
$$

where $N(v)$ is the set of neighbours of $v$.

## Sources

- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 24, pp. 613–632, §2.
