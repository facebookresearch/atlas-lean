# Morris's 1/2 bound on the contagion threshold

In the [networked coordination game](networked-coordination-game-and-contagion-threshold.md) each vertex chooses between an old and a new behaviour, and adopting the new one is a best response at a vertex $v$ exactly when $q\deg(v)$ is at most the number of neighbours of $v$ that have adopted it. Under the best-response dynamics every vertex updates to its best response in each round; under the progressive dynamics adopters also keep the new behaviour. A set of initial adopters is contagious when every vertex eventually adopts the new behaviour permanently, and the contagion threshold is the supremum of the $q \in [0,1]$ for which some finite set is contagious under the progressive dynamics.

Let $G$ be an infinite locally finite graph without isolated vertices. Then for every $q > 1/2$ no finite set is contagious, under the progressive dynamics or under the best-response dynamics; hence the contagion threshold of $G$ is at most $1/2$.

## Sources

- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 24, §2, Theorems 2.1 and 2.2 (numbering of the author's version), stated there for countably infinite, locally finite graphs and $0 < q < 1$, with the threshold defined by the best-response dynamics and no hypothesis on isolated vertices; the version above is derived here.
- Stephen Morris, "Contagion", Review of Economic Studies 67(1) (2000), 57–78, credited by Kleinberg for Theorems 2.1 and 2.2.
