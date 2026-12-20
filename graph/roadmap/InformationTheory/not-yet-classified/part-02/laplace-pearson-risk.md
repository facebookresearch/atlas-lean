# Add-one smoothing controls forward Pearson estimation risk

On a probability space let $N_i$ be the counts for $n$ draws on $k>0$ categories with law
$p$. It suffices that the counts sum to $n$ almost surely and each has its binomial marginal
with success probability $p_i$. Set $q_i=(N_i+1)/(n+k)$. The expected forward Pearson loss
$E\sum_i(p_i-q_i)^2/q_i$ is at most $(k-1)/(n+1)$. Its exact value falls short of this bound
by $((n:ℝ)+k)/(n+1)$ times $\sum_i p_i(1-p_i)^{n+1}$. Zero source probabilities are allowed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.10(b), displayed Pearson bound and reciprocal-count identity, p. 665. The exercise asks for an upper bound with add-one smoothing under independent sampling and gives a reciprocal-moment hint. The exact correction to the risk, including zero probabilities and the weaker binomial-marginal hypotheses, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
