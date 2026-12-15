# The H_k price of stability is tight on directed single-sink networks

For every $k \ge 1$ and every $r < H_k$ there is $\varepsilon > 0$ and a directed single-sink fair connection game on $k + 2$ vertices (zero-cost feeder arcs from each source to a hub, a shared trunk of cost $1 + \varepsilon$ from the hub to the sink, and a private bypass of cost $1/i$ for source $i$) whose unique pure Nash equilibrium costs more than $r$ times the optimum. At $\varepsilon = 0$ both the all-bypass profile (cost $H_k$) and the all-trunk profile (cost $1$) are pure Nash equilibria. In the undirected counterpart of this network the price of stability is $1$.

## Proof sketch

Anshelevich et al. (Section 1, on Figure 1.1) give this: "The optimal solution would connect all agents through the common path for a total cost of $1 + \epsilon$. However, if this solution were offered to the users, they would defect from it one by one to their alternative paths. The unique Nash equilibrium has a cost of $\sum_{i=1}^k \frac{1}{i} = H(k)$." As printed, the source's statement omits the hypothesis $k \ge 2$, without which its optimal cost of $1 + \epsilon$ does not hold; the statement above compares with the optimum itself.

## Depends on

- [Fair connection game on a network](fair-connection-game-on-a-network.md)
- [Price of stability](../../price-of-anarchy/is-price-of-stability.md)
- [Pure Nash equilibrium](../../potential-games/is-pure-nash.md)

## Proof depends on

- [Price of stability of fair cost sharing is at most H(k)](../../potential-games/exists-is-pure-nash-network-cost-le.md)

## Sources

- Elliot Anshelevich et al., "The Price of Stability for Network Design with Fair Cost Allocation", SIAM Journal on Computing, 2008, Section 1 and Figure 1.1, read in the authors' copy <https://timroughgarden.org/papers/pos.pdf>.
- Tim Roughgarden and Eva Tardos, "Introduction to the Inefficiency of Equilibria", Algorithmic Game Theory, Cambridge University Press, 2007.
- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, Section 19.3 (Example 17.3, Figure 19.3(b), p. 494) and Open Problems ("if the edges are undirected, then the price of stability falls to 1"), read in the authors' copy <https://www.cs.cornell.edu/~eva/agtchap19.pdf>.
