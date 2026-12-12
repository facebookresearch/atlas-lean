# Running maximum of a fair simple random walk

Let $\Omega$ be a set and $X_0, X_1, X_2, \dots$ integer-valued functions on $\Omega$, the steps of the walk; $X_{i-1}$ is the source's step $\xi_i$. For the fair simple random walk they are independent random variables equal to $+1$ or $-1$ with probability $\tfrac12$ each, but the definition uses no assumption on them. For $\omega \in \Omega$ and an integer $k \ge 0$, let $S_k(\omega) = X_0(\omega) + \dots + X_{k-1}(\omega)$ be the [position after $k$ steps](walk-position.md), with $S_0(\omega) = 0$ (the empty sum). For every integer $n \ge 0$, the running maximum is

$$
M_n(\omega) = \max_{0 \le k \le n} S_k(\omega).
$$

The index range includes $k = 0$, so $M_0 = 0$.

## Remarks

The source's claims beyond the statement above. Siegrist, for the simple symmetric random walk $X$ with maximum position $Y_n$: "Note that $Y_n$ takes values in the set $\{0, 1, \ldots, n\}$." and "Note first that $Y_n \ge y$ if and only if $X_i = y$ for some $i \in \{0, 1, \ldots, n\}$." (The Simple Random Walk, section *The Maximum Position*, and the proof of its maximum-position distribution).

## Related topics

- [First Passage Time](first-passage-time.md): for an integer level $a \ge 1$, the first time $k \ge 0$ with $S_k = a$, and $+\infty$ if there is none.
- [Step pattern probability](step-pattern-probability.md): for independent fair $\pm 1$ steps, every step pattern of length $n$ has probability $2^{-n}$.
- [Finite path counting](finite-path-counting.md): for independent fair $\pm 1$ steps, every event determined by $(S_0, \dots, S_n)$ has probability equal to its number of lattice paths divided by $2^n$.

## Sources

- Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, [The Simple Random Walk, The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html).
- William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks).
