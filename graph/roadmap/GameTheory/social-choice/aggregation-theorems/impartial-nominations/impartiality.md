# Impartiality of a nomination rule

Let $N$ be a set of agents with decidable equality. A [nomination rule](nomination-rule.md) $\phi$ is *impartial* if [changing only the nomination](ballot-update.md) of any agent $i$ cannot affect whether $i$ wins. For every profile $x \in N^N_-$, every $i \in N$ and every $y_i \in N \setminus \{i\}$, this requires

$$\phi(x) = i \quad\Longleftrightarrow\quad \phi(y_i,x_{-i}) = i.$$

## Sources

- R. Holzman and H. Moulin, [*Impartial Nominations for a Prize*](https://doi.org/10.3982/ECTA10523), *Econometrica* 81(1) (2013), §1.2, pp. 174–175 (not read; unverified).
