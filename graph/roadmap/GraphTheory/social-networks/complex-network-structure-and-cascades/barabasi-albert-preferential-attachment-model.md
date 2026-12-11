# Barabási–Albert preferential attachment model

The rigorous Bollobás–Riordan–Spencer–Tusnády (LCD) formulation of the **Barabási–Albert preferential attachment model** with integer parameter $m \ge 1$ is the sequence of laws $(P_t)_{t \ge 0}$ of the growing random multigraph $G_m^{(t+1)}$ with $t + 1$ vertices and $m(t + 1)$ edges (loops and multiple edges allowed, each new edge oriented out of the vertex that adds it): $P_0$ is the single vertex with $m$ loops, and $G_m^{(t+2)}$ arises from $G_m^{(t+1)}$ by adding one vertex whose $m$ edges are attached one at a time, the $j$-th of them ($0 \le j < m$) to a vertex $w$ with probability $\bigl(d_j(w) + [w \text{ is the arriving vertex}]\bigr)/(2E_j + 1)$, where $d_j$ is the degree (a loop counting twice) in the graph formed by the old edges and the first $j$ new edges, and $E_j = m(t + 1) + j$ is the number of edges already present; every other configuration has probability $0$.

## Expansion

Statement prerequisites:

None. The discrete-time Markov graph process is defined explicitly by the transition probabilities above.

## Sources

- A.-L. Barabási and R. Albert, ["Emergence of scaling in random networks"](https://doi.org/10.1126/science.286.5439.509), *Science* 286 (1999), no. 5439, 509–512. This is the informal preferential-attachment model; the precise formulation above is not stated there.
- B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, ["The degree sequence of a scale-free random graph process"](https://doi.org/10.1002/rsa.1009), *Random Structures & Algorithms* 18 (2001), no. 3, 279–290, Section 2. [Equation (1) and the following paragraph, p. 3](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10) give the sequential degree-proportional rule, outward half-edge, and starting vertex with loops.
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Chapter 8, Section 8.2. See Eq. (8.2.1), with $\delta=0$.
