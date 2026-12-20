# Individual sufficiency as a garbling

Let $S$ and $S'$ be information structures for a
finite set of players and a nonempty set of states, with finite signal sets $T_i$ and $T'_i$ and
signal distributions $\pi$ and $\pi'$, where $\pi(t \mid \theta)$ is the probability of the signal
profile $t$ in the state $\theta$. Then $S$ is individually sufficient for $S'$ (some
combination of $S$ and $S'$ makes each player's conditional probability of her signal in $S'$,
given the signal profile of $S$ and the state, independent of the other players' signals in $S$
and of the state, wherever it is defined) if and only if there are an information structure
$S^*$ with signal sets $T_i \times T'_i$ and signal
distribution $\pi^*$ that is a combination of $S$ and $S'$, that is
$\sum_{t'} \pi^*((t, t') \mid \theta) = \pi(t \mid \theta)$ and
$\sum_t \pi^*((t, t') \mid \theta) = \pi'(t' \mid \theta)$ for all signal profiles and states,
and garblings $g_i$, probability vectors $g_i(t_i)$ on $T'_i$ for each player $i$ and signal
$t_i \in T_i$, such that for every player $i$, signal profile $t$ of $S$, state $\theta$ and signal
$t'_i \in T'_i$

$$\sum_{t'_{-i}} \pi^*((t_i, t_{-i}), (t'_i, t'_{-i}) \mid \theta) =
  g_i(t_i)(t'_i) \, \pi(t \mid \theta).$$

In words, each player's signal in $S'$ is a garbling of her own signal in $S$ that carries no
further information about the state or about the others' signals in $S$. Here $(t, t')$ is the
signal profile of $S^*$ that gives each player $j$ the pair $(t_j, t'_j)$, the profile
$t = (t_i, t_{-i})$ consists of the signal $t_i$ of player $i$ and the signals $t_{-i}$ of the
other players in $S$, and the sum runs over the signals $t'_{-i}$ of the other players in $S'$.

## Sources

- derived here, for the discussion following Definition 6 (p. 497) of D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*, Theoretical Economics 11(2) (2016) 487–522 (not read; unverified), which says there, for finitely many players with finite signal sets and a finite set of states, that a player's signal in the combination tells nothing new about the state beyond her own signal, and nothing new about the others' signals.
