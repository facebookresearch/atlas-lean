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
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Proof outline

If $a = b$, the two flows agree by the initial condition. Let $a < b$. A flow is required to solve the equation only on the open interval, so first extend that to the endpoints. On $(a, b)$ the derivative $\dot p = pQ$ is continuous, and it tends to $p(a)Q(a)$ as $\tau \downarrow a$ because $p$ and $Q$ are continuous at $a$; by the mean value theorem $p$ therefore has the one-sided derivative $p(a)Q(a)$ at $a$, and likewise at $b$. Hence a flow lies in $C^{1}([a, b])$ and satisfies $\dot p(\tau) = p(\tau)Q(\tau)$ at every $\tau \in [a, b]$, which is the solution class of the cited theorem.

That equation is the row form of a linear system. Transposing, $\dot{p}(\tau)^{\mathsf{T}} = Q(\tau)^{\mathsf{T}} p(\tau)^{\mathsf{T}}$, so with $A(\tau) = Q(\tau)^{\mathsf{T}}$, $n = \lvert S \rvert$ and $I = [a, b]$ the cited theorem applies: transposition is an isometry, so continuity of $\tau \mapsto Q(\tau)$ gives $A \in C(I, \mathbb{R}^{n \times n})$, and uniqueness on all of $I$ follows.

Directly, the difference $d = p - q$ is continuous on $[a, b]$, vanishes at $a$ and satisfies $d'(\tau) = d(\tau)Q(\tau)$. Continuity of $Q$ on the compact $[a, b]$ bounds $\lVert Q(\tau) \rVert$ by some $M$, so $\lVert d(\tau) \rVert \le \int_a^\tau M \lVert d(\sigma) \rVert \, \mathrm{d}\sigma$, and Grönwall's inequality forces $d \equiv 0$.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's preliminary version of the AMS edition (Graduate Studies in Mathematics 140, 2012), <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf> (read 2026-12-14): Sec. 3.4, "General linear first-order systems", Theorem 3.9, p. 81. For $\dot x(t) = A(t)x(t)$ with $A \in C(I, \mathbb{R}^{n \times n})$ it gives a unique solution satisfying a given initial condition, defined for all $t \in I$. Nothing here was checked against the published printing.
- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Chapter 2 (background: the forward and backward equations for a finite chain, in the time-homogeneous case).
