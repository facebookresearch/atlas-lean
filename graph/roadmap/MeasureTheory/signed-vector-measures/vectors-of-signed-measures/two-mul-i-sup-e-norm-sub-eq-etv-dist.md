# The total variation distance is twice the supremum over events

Let $\sigma$ and $\tau$ be
signed measures on a measurable space $S$ with the same total mass, $\sigma(S) = \tau(S)$. Then

$$
2 \sup_B \lvert \sigma(B) - \tau(B) \rvert = \lvert \sigma - \tau \rvert(S),
$$

the supremum over the measurable sets $B \subseteq S$, where $\lvert \sigma - \tau \rvert(S)$, the
total variation of $\sigma - \tau$, is Mathlib's total variation distance `VectorMeasure.etvDist`
of $\sigma$ and $\tau$; both sides are in $[0, \infty]$.

## Sources

- derived here from a Hahn decomposition $(P, P^c)$ of $\sigma - \tau$: the total variation is $(\sigma - \tau)(P) - (\sigma - \tau)(P^c)$, which is $2 (\sigma - \tau)(P)$ as the total masses agree, and the supremum is $(\sigma - \tau)(P)$.
