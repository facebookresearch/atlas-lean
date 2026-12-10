# Poisson law of counts from a steady source

If counts arrive at a constant mean rate $\lambda$, with the chance of a count in a short interval independent of earlier counts, the probability of exactly $n$ counts in a time $t$ is $(\lambda t)^n e^{-\lambda t}/n!$, the unique solution of Bateman's equations.

Let $\lambda > 0$. Bateman's equations are, for functions $W_n \colon [0, \infty) \to \mathbb{R}$ ($n = 0, 1, 2, \dots$) continuous on $[0, \infty)$ and differentiable on $(0, \infty)$,

$$W_0' = -\lambda W_0, \qquad W_n' = \lambda\,(W_{n-1} - W_n) \quad (n \ge 1), \qquad W_0(0) = 1, \quad W_n(0) = 0 \quad (n \ge 1).$$

1. Their unique solution is $W_n(t) = \dfrac{(\lambda t)^n}{n!}\, e^{-\lambda t}$.
2. For every $t \ge 0$, $\sum_{n \ge 0} W_n(t) = 1$, $\sum_{n \ge 0} n\, W_n(t) = \lambda t$ and $\sum_{n \ge 0} (n - \lambda t)^2\, W_n(t) = \lambda t$.
3. Let $\mu = \lambda t > 0$. Then $W_n(t) / W_{n-1}(t) = \mu / n$ for $n \ge 1$, so the most probable count is $\lfloor \mu \rfloor$ when $\mu$ is not an integer; when $\mu$ is an integer, the counts $\mu - 1$ and $\mu$ are equally probable and more probable than every other count.
4. If the counts in $K$ disjoint intervals of length $t$ are independent with this law, the expected number of intervals with exactly $n$ counts is $K \mu^n e^{-\mu} / n!$.

The equations say that in each short interval $dt$ a count occurs with probability $\lambda\, dt$ whatever happened before. That holds for a source whose activity is constant over the observation, its half-life being long compared with the counting time, and for a detector that loses no counts. Bateman notes that the equations are those of a chain of changes with equal constants, so $W_n(t)$ is the fraction of a unit amount of the first member found as the member $n + 1$ steps down at time $t$.

Observations, not part of the model: Rutherford and Geiger recorded 10,097 scintillations in 2608 intervals of one eighth of a minute, an average of 3.87 per interval, and the numbers of intervals with each count agreed with part 4; for three counts the observed and calculated numbers were both 525.

## Depends on

None.

## Proof depends on

- [Relaxation with zero input is exponential decay](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/amount-bolus.md): the equation for $W_0$
- [Variation-of-constants solution of a linear relaxation equation](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/relaxation.md): each $W_n$ with $n \ge 1$ solves a relaxation equation with input $\lambda W_{n-1}$

## Expansion

By induction on $n$: $W_0 = e^{-\lambda t}$, and $W_n(t) = \int_0^t e^{-\lambda(t - s)} \lambda W_{n-1}(s)\, ds = e^{-\lambda t} \int_0^t \lambda^n s^{n-1}/(n-1)!\, ds$. Uniqueness holds equation by equation. Part 2 is the exponential series and its first two derivatives. Part 3 compares consecutive terms. Part 4 is linearity of expectation over the $K$ intervals.

## Sources

- E. Rutherford, H. Geiger and H. Bateman, "The probability variations in the distribution of α particles", *Philosophical Magazine*, Series 6, 20 (1910), 698–707; the counting data in the table on p. 701, and H. Bateman, "On the probability distribution of α particles", the appended note, pp. 704–707. [doi:10.1080/14786441008636955](https://doi.org/10.1080/14786441008636955)
