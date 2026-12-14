# Lévy's first arcsine law for the last visit to zero

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion on a probability space: a process whose finite-dimensional laws are those of Brownian motion started at $0$, with every $B_s$ measurable and every sample path continuous. For any fixed $t > 0$, define the last visit to the origin by time $t$ by

$$
g_t = \sup\{s \in [0, t] : B_s = 0\},
$$

taken as $0$ if there is no such $s$. Then $g_t / t$ has the [standard arcsine distribution](arcsine-distribution.md), the law on $\mathbb R$ with density $\frac{1}{\pi \sqrt{x(1 - x)}}$ on $(0, 1)$ and $0$ elsewhere.

## Related topics

- [Distribution function of the last Brownian zero](../../../not-yet-classified/part-17/brownian-last-zero/last-zero-cdf.md): for every $u \in [0, 1]$,

    $$
    \mathbb{P}(g_t \le u t) = \frac{2}{\pi} \arcsin(\sqrt{u}) = \int_0^u \frac{dx}{\pi \sqrt{x(1 - x)}}.
    $$

- [Probability of a zero-free interval](../../../not-yet-classified/part-17/brownian-last-zero/measure-no-zero-ioo.md): for $0 < a < b$, the probability that Brownian motion avoids zero on $(a, b)$ is $\frac{2}{\pi} \arcsin\bigl(\sqrt{a/b}\bigr)$.

## Sources

- P. Lévy, *Sur certains processus stochastiques homogènes*, Compositio Math. 7 (1940), 283–339, [NUMDAM](https://www.numdam.org/item/CM_1940__7__283_0/).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9780511750489).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), Chapter III, [Springer](https://doi.org/10.1007/978-3-662-06400-9).
- R. Durrett, *Probability: Theory and Examples*, 5th ed., [Example 7.4.3, (7.4.7), p. 374](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=382). The example takes $t = 1$; the statement here allows every fixed $t > 0$.
