# A parity predictor for low-influence functions

Let $f$ take values $\pm1$ on $n$
independent uniform signs, with variance at least $1/2$. Its total influence $I$ is the sum
of the coordinate-flip disagreement probabilities. Set $k=\lceil8I\rceil$. There exists a
nonempty set $S$ of at most $k$ positions for which
$4(1+64I^3 9^k)^k\widehat f(S)^2\ge1$. Here $\widehat f(S)$ is the mean of $f$ times the
product of the signs in $S$. Choosing the better output sign for this parity gives prediction
accuracy $(1+|\widehat f(S)|)/2$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Corollary 9.32, p. 270, gives a nonempty parity of degree $O(I)$ with squared coefficient at least $\exp(-O(I^2))$ when variance is at least one half. The concrete cutoff and finite lower bound are proved here.
