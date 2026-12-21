# Sublinear external regret makes the positive welfare shortfall vanish

Fix a finite player set with arbitrary actions, a benchmark $b$, and real parameters with
$1+μ>0$. Welfare covers the sum of utilities and the game is smooth at $b$. In an infinite
sequence of profiles suppose that every player's cumulative gain from any fixed action on each
positive prefix of length $T$ is bounded by $R_i(T)$, with $R_i(T)/T\to0$. The positive part
of $λ V(b)/(1+μ)$ minus the prefix-average welfare tends to zero. When $V(b)>0$, dividing by
$V(b)$ gives the relative guarantee, with no claim that the sequence itself converges.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.13, p. 169, asks for asymptotic welfare under sublinear regret using (8.1), (8.2) and (8.4). The one-sided limit for a fixed benchmark and the normalized positive-value version are proved here.
