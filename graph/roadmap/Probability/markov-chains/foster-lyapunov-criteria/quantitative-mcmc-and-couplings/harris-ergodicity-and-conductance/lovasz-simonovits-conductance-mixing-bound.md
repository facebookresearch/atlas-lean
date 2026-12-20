# Lovász–Simonovits s-conductance mixing bound

For a lazy reversible Markov chain started from an $M$-warm distribution, the total-variation distance to stationarity after $t$ steps decays geometrically at rate $1 - \frac{1}{2}\Phi_s^2$ up to an additive warm-start truncation error $M s$.

Let $P$ be a lazy Markov transition kernel on $(\mathcal{X}, \mathcal{B})$ (meaning $P(x, \{x\}) \ge 1/2$ for all $x \in \mathcal{X}$, or $P = \frac{1}{2}(I + K)$ for a Markov kernel $K$) that is reversible with respect to its invariant probability measure $\pi$. Let $\mu_0$ be an $M$-warm initial distribution ($M \ge 1$) and fix $s \in (0, 1/2)$ with $s$-conductance $\Phi_s > 0$. Suppose $\pi$ is atom-free. Then for every integer $t \ge 0$,

$$
\|\mu_0 P^t - \pi\|_{\mathrm{TV}} \le M s + M \left(1 - \frac{\Phi_s^2}{2}\right)^t.
$$

## Depends on

- [s-Conductance and M-warm initial distributions](s-conductance-and-warm-start-mixing.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Distance to stationarity and total-variation mixing time](../../../mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md)

## Proof depends on

- [s-Conductance and M-warm initial distributions](s-conductance-and-warm-start-mixing.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Expansion

Derive the bound above from Corollary 1.6 of the source, in its atom-free form, which is stated in terms of $H_s = \sup\{|\mu_0(A) - \pi(A)| : \pi(A) \le s\}$, by bounding $H_s$ and $H_s / s$ for an $M$-warm $\mu_0$.

## Sources

- L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume algorithm*, Random Structures & Algorithms 4(4) (1993), 359–412, Theorem 1.4 and Corollary 1.6 (with Remark (1) after it: the factor 2 can be discarded if the stationary distribution is atom-free), [DOI:10.1002/rsa.3240040402](https://doi.org/10.1002/rsa.3240040402).
