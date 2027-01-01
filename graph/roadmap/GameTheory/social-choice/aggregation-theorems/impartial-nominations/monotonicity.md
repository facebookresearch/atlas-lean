# Monotonicity of a nomination rule

Let $N$ be a set of agents with decidable equality. A [nomination rule](nomination-rule.md) $\phi$ is *monotone* if, for every pair of distinct agents $i,j \in N$ and every profile $x \in N^N_-$,

$$\phi(x) = i \quad\Longrightarrow\quad \phi(i,x_{-j}) = i.$$

Here $(i,x_{-j})$ [changes only the nomination](ballot-update.md) of $j$, who now nominates the winner $i$.

## Sources

- R. Holzman and H. Moulin, [*Impartial Nominations for a Prize*](https://doi.org/10.3982/ECTA10523), *Econometrica* 81(1) (2013), §1.2, p. 175 (not read; unverified).
