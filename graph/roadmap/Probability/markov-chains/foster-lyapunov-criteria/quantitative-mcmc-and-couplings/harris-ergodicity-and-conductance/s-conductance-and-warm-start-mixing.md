# s-Conductance and M-warm initial distributions

The $s$-conductance ignores subsets of stationary mass at most $s$, allowing conductance mixing bounds to apply on continuous or unbounded state spaces where tiny corners have vanishing ordinary conductance, provided the initial law is $M$-warm.

Let $P$ be a Markov transition kernel on $(\mathcal{X}, \mathcal{B})$ with invariant probability measure $\pi$. For any measurable set $A \in \mathcal{B}$, define the ergodic flow out of $A$ by

$$
Q(A, A^c) := \int_A P(x, A^c) \, \pi(dx).
$$

For a cutoff parameter $s \in [0, 1/2)$, the **$s$-conductance** of $(P, \pi)$ is

$$
\Phi_s := \inf \left\{ \frac{Q(A, A^c)}{\min(\pi(A), \pi(A^c)) - s} : A \in \mathcal{B}, \; s < \pi(A) < 1 - s \right\},
$$

with $\Phi_0$ recovering the ordinary conductance $\Phi$. Because $\pi$ is invariant for $P$, $Q(A, A^c) = \pi(A) - Q(A, A) = Q(A^c, A)$ holds automatically (even without reversibility), so the infimum may be restricted to $s < \pi(A) \le 1/2$ with denominator $\pi(A) - s > 0$.

An initial probability measure $\mu_0$ on $(\mathcal{X}, \mathcal{B})$ is **$M$-warm** with respect to $\pi$ (for a constant $M \ge 1$) if $\mu_0(A) \le M \, \pi(A)$ for every $A \in \mathcal{B}$ (equivalently, $\mu_0 \ll \pi$ and $\|d\mu_0 / d\pi\|_{L^\infty(\pi)} \le M$).

## Depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Conductance of a set for a Markov kernel](../../../mixing-times-and-card-shuffling/canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)

## Proof depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)
- [Conductance of a set for a Markov kernel](../../../mixing-times-and-card-shuffling/canonical-paths-and-multicommodity-flow/cheeger-s-inequality-the-easy-direction/conductance.md)

## Sources

- L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume algorithm*, Random Structures & Algorithms 4(4) (1993), 359–412, §1, [DOI:10.1002/rsa.3240040402](https://doi.org/10.1002/rsa.3240040402).
