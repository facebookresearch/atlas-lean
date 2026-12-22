# One-sided Hoeffding tails for adaptive event counts

Let $N$ count successes in $n$
steps and fix real numbers $p_i$. If the step-$i$ success probability is at most $p_i$ on every
history of positive probability, then $\Pr(N\ge\sum_i p_i+\varepsilon)\le e^{-2\varepsilon^2/n}$ for
$\varepsilon\ge0$. If it is at least $p_i$, then $\Pr(N\le\sum_i p_i-\varepsilon)$ has the
same upper bound. At horizon zero the bound is read as one.

## Sources

- Bartlett and Reeves, *Concentration Inequalities: Hoeffding and McDiarmid*, [§2, Lemma 2.1, p. 2, and §3, proof on p. 4](https://people.eecs.berkeley.edu/~bartlett/courses/281b-sp08/13.pdf#page=2), for the bounded-range exponential estimate and iteration over histories; the event-count form with one-sided bounds on conditional probabilities is derived here.
