# Anonymous ballots for a nomination rule

Let $N$ be a finite set of agents with decidable equality. A [nomination rule](nomination-rule.md) $\phi$ has *anonymous ballots* if any two profiles $x,y \in N^N_-$ that give every agent the same [score](nomination-score.md) have the same winner:

$$(\forall i \in N,\ s_i(x) = s_i(y)) \quad\Longrightarrow\quad \phi(x) = \phi(y).$$

## Sources

- R. Holzman and H. Moulin, [*Impartial Nominations for a Prize*](https://doi.org/10.3982/ECTA10523), *Econometrica* 81(1) (2013), §3, p. 185 (not read; unverified).
