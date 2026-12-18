# Social optima of the local connection game

Let $n = |V| \ge 1$. For $\alpha \ge 2$ the star minimizes network cost, with cost $\alpha (n-1) + 2(n-1)^2$; for $0 \le \alpha \le 2$ the complete graph minimizes network cost. More precisely, a connected graph attains the lower bound $\alpha|E| + 2n(n-1) - 2|E|$ iff its diameter is at most $2$; hence for $0 \le \alpha < 2$ the complete graph is the unique optimum, for $\alpha > 2$ the optima are exactly the stars, and for $\alpha = 2$ the optima are exactly the connected graphs of diameter at most $2$.

## Proof sketch

In a connected graph every pair at distance $1$ is an edge and every other pair is at distance at least $2$, giving the lower bound; equality holds iff all distances are at most $2$. Among connected graphs of diameter at most $2$, minimizing $(\alpha-2)|E|$ picks the complete graph for $\alpha<2$, the stars for $\alpha>2$, and every such graph for $\alpha=2$.

## Depends on

- [Local connection (network creation) game](local-connection-network-creation-game.md)

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 19, §19.2.1 and §19.2.2, Lemma 19.1 and its proof.
- Alex Fabrikant et al., "On a Network Creation Game", Proceedings of the Twenty-Second Annual Symposium on Principles of Distributed Computing, 2003.
