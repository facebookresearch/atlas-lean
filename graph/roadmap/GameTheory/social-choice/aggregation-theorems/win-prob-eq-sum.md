# The probability that a random coalition wins, as a finite sum

Let $N$ be a finite set of
voters, $v$ a cooperative game on $N$ whose coalitions are all worth $0$ or $1$, and
$p \in [0, 1]$. Then

$$P_p(v) = \sum_{S \subseteq N} p^{\lvert S\rvert} (1 - p)^{\lvert N\rvert - \lvert S\rvert} v(S),$$

where $P_p(v)$ is the probability that $v(S) = 1$ when the random coalition $S \subseteq N$
contains each voter independently with probability $p$.

## Sources

- derived here, for $P_p(G)$ of G. Kalai, *Social Indeterminacy*, Econometrica 72(5) (2004) 1565–1581; read in the discussion-paper version, Center for the Study of Rationality, Hebrew University, Discussion Paper 362 (June 2004), p. 6.
