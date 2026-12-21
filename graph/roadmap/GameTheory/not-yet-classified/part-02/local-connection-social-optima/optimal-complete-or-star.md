# Link price determines whether stars or the complete network are optimal

On a finite nonempty set of players, suppose a nonnegative real price $a$ is paid once for
each undirected edge. Add shortest-path distances over all ordered vertex pairs, charging
infinite cost to disconnected pairs. For $a\le 2$, no network costs less than the complete
graph. For $a\ge 2$, no network costs less than a star with any specified center. Both
conclusions apply at price two.

## Sources

- E. Tardos and T. Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.2, Lemma 19.1, p. 488, gives optimality of stars for prices at least two and the complete graph for prices at most two. The graph-cost comparison counting each link once, including singleton and disconnected competitors where applicable, is the formulation here.
