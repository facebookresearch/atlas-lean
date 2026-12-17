# With one player, individual sufficiency is Blackwell's sufficiency

Consider a single
player and a nonempty set of states. Let $S$ and $S'$ be information structures for that player,
with finite signal sets $X$ and $Y$ and signal distributions $\pi$ and $\pi'$, where
$\pi(x \mid \theta)$ is the probability of the signal $x$ in the state $\theta$. Then $S$ is
individually sufficient for $S'$ (some combination of $S$ and $S'$ makes the conditional
probability of the signal in $S'$, given the signal in $S$ and the state, independent of the
state, wherever it is defined) if and only if $S$ is sufficient for $S'$ in Blackwell's sense:
there is a garbling $g$, a probability vector $g(x)$ on $Y$ for each signal $x \in X$, such that
$\pi'(y \mid \theta) = \sum_{x \in X} \pi(x \mid \theta) \, g(x)(y)$ for every state $\theta$
and signal $y \in Y$.

## Sources

- derived here, for the discussion following Definition 6 (p. 497) of D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*, Theoretical Economics 11(2) (2016) 487–522 (not read; unverified), which says there, for a finite set of states, that with a single player individual sufficiency is the sufficiency order on experiments of D. Blackwell, *Comparison of experiments*, Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability (1951) 93–102 (not read; unverified), and *Equivalent comparisons of experiments*, Annals of Mathematical Statistics 24 (1953) 265–272 (not read; unverified).
