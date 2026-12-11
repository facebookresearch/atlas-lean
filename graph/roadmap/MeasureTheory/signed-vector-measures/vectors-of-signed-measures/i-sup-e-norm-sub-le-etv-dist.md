# The supremum over events is at most the total variation distance

Let $\sigma$ and $\tau$
be signed measures on a measurable space $S$. Then

$$
\sup_B \lvert \sigma(B) - \tau(B) \rvert \le \lvert \sigma - \tau \rvert(S),
$$

the supremum over the measurable sets $B \subseteq S$, where $\lvert \sigma - \tau \rvert$ is the
total variation of $\sigma - \tau$, so that the right side is Mathlib's total variation distance
`VectorMeasure.etvDist` of $\sigma$ and $\tau$; both sides are in $[0, \infty]$.

## Sources

- derived here from $\lvert (\sigma - \tau)(B) \rvert \le \lvert \sigma - \tau \rvert(B)$ for every measurable set $B$.
