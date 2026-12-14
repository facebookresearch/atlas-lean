# Uniqueness of forward flows

Let $S$ be finite, let $\tau \mapsto Q(\tau)$ be a continuous path of [rate matrices](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on $[a, b]$, and let $p_a$ be a law on $S$.

**Claim.** There is at most one [forward Kolmogorov flow](is-forward-flow.md) $p$ on $[a, b]$ with $p(a) = p_a$: if $p$ and $q$ both satisfy $p'(\tau) = p(\tau)Q(\tau)$ on $(a, b)$, are continuous on $[a, b]$ and agree at $a$, then $p = q$ on $[a, b]$.

With [existence](exists-is-forward-flow.md), this justifies speaking of *the* flow from a given initial law.

## Context

The forward equation is a linear ODE on the finite-dimensional space of signed measures on $S$, with coefficients continuous on a compact interval. Uniqueness is the standard Grönwall argument, but the statement is what lets a definition say "the flow", so it is recorded on its own page rather than left implicit.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Forward Kolmogorov flow](is-forward-flow.md)

## Proof depends on

- [Forward Kolmogorov flow](is-forward-flow.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Proof outline

The difference $d = p - q$ is continuous on $[a, b]$, vanishes at $a$ and satisfies $d'(\tau) = d(\tau)Q(\tau)$. Continuity of $Q$ on the compact $[a, b]$ bounds $\lVert Q(\tau) \rVert$ by some $M$, so $\lVert d(\tau) \rVert \le \int_a^\tau M \lVert d(\sigma) \rVert \, \mathrm{d}\sigma$, and Grönwall's inequality forces $d \equiv 0$.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Chapter 2 (the forward and backward equations for a finite chain).
