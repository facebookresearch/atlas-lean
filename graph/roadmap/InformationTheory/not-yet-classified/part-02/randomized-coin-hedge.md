# Optimal random hedging between a coin frequency and one half

From $n>0$ independent tosses with unknown head probability $p$, use the empirical frequency
with probability $d\in[0,1]$ and otherwise report $1/2$, choosing independently of the tosses.
The quadratic risk at $p$ is $dp(1-p)/n+(1-d)(p-1/2)^2$. Its largest value over $p$ is
$\max(d/(4n),(1-d)/4)$, attained at a fair coin or an endpoint. Among these randomized rules
the minimum worst risk is $1/[4(n+1)]$, attained only for $d=n/(n+1)$. This does not optimize
over all possible estimators.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.7(d), (VI.12), p. 663. The exercise asks to optimize the random choice between the sample frequency and one half and displays a minimax upper bound. The exact risk curve, its worst value and the unique optimal mixing probability within this family are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
