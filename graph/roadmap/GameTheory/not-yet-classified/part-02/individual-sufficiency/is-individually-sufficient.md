# Individual sufficiency of information structures

Let $S$ and $S'$ be information
structures for a finite set of players and a set of states, with finite signal sets $T_i$ and
$T'_i$ and signal distributions $\pi$ and $\pi'$, where $\pi(t \mid \theta)$ is the probability of
the signal profile $t$ in the state $\theta$. Then $S$ is individually sufficient for $S'$ if there
is an information structure $S^*$ with signal sets $T_i \times T'_i$ and signal distribution
$\pi^*$ that is a combination of $S$ and $S'$, that is
$\sum_{t'} \pi^*((t, t') \mid \theta) = \pi(t \mid \theta)$ and
$\sum_t \pi^*((t, t') \mid \theta) = \pi'(t' \mid \theta)$ for all signal profiles $t$ of $S$
and $t'$ of $S'$ and all states $\theta$, such that for every player $i$ the conditional probability

$$\Pr(t'_i \mid t_i, t_{-i}, \theta) =
  \frac{\sum_{t'_{-i}} \pi^*((t_i, t_{-i}), (t'_i, t'_{-i}) \mid \theta)}
    {\sum_{\tilde t'_i, t'_{-i}} \pi^*((t_i, t_{-i}), (\tilde t'_i, t'_{-i}) \mid \theta)}$$

is independent of $t_{-i}$ and $\theta$ whenever the denominator is nonzero: any two signal
profiles of $S$ with the same signal of player $i$, in any two states, with nonzero denominators,
give the same conditional probability of each signal $t'_i$ of player $i$ in $S'$. Here $(t, t')$
is the signal profile of $S^*$ that gives each player $j$ the pair $(t_j, t'_j)$, $t_{-i}$ and
$t'_{-i}$ are the signals of the players other than $i$ in $S$ and in $S'$, and $\tilde t'_i$
ranges over the signals of player $i$ in $S'$.

## Sources

- D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*, Theoretical Economics 11(2) (2016) 487–522, Definition 4 (p. 494, combinations) and Definition 6 (p. 497) (not read; unverified), which are stated there for finitely many players with finite signal sets and a finite set of states.
