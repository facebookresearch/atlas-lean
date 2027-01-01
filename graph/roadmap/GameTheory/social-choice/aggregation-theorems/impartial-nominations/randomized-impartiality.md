# Impartiality of a randomized nomination rule

Let $N$ be a set of agents with decidable equality. A [randomized nomination rule](randomized-rule.md) $\varphi$ is *impartial* if [changing only the nomination](ballot-update.md) of any agent $i$ cannot affect the probability that $i$ wins. For every profile $x \in N^N_-$, every $i \in N$ and every $y_i \in N \setminus \{i\}$, this requires

$$\varphi_i(y_i,x_{-i}) = \varphi_i(x).$$

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>. Section 4, p. 188: the randomized form of impartiality.
