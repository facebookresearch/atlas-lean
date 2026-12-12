# Total variation distance from a combination of signed measures to a finite measure

Let $S$
be a measurable space, $\iota$ a finite type, $\mu = (\mu^{(i)})_{i \in \iota}$ signed measures on
$S$, $c \in \mathbb{R}^\iota$, and $P$ a finite measure on $S$, and let
$\sigma = \sum_i c_i \, \mu^{(i)}$. Then

$$
\sup_B \Big\lvert \sum_i c_i \, \mu^{(i)}(B) - P(B) \Big\rvert \le \lvert \sigma - P \rvert(S),
$$

the supremum over the measurable sets $B \subseteq S$, where $\lvert \sigma - P \rvert(S)$ is
Mathlib's total variation distance `VectorMeasure.etvDist` of $\sigma$ and $P$, read as a signed
measure; and if $P$ is a probability measure and $\sum_i c_i \, \mu^{(i)}(S) = 1$, then twice the
supremum is $\lvert \sigma - P \rvert(S)$. Both sides are in $[0, \infty]$.

## Sources

- derived here from `iSup_eNorm_sub_le_etvDist` and `two_mul_iSup_eNorm_sub_eq_etvDist`.
