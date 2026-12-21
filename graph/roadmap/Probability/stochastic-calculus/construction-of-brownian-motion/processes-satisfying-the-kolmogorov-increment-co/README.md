# Processes satisfying the Kolmogorov increment condition

Let $X$ be a process on a measured outcome space with measure $P$, with time and state spaces carrying extended pseudometrics $d_T,d_E$. For real $p,q$ and a finite nonnegative constant $M$, the Kolmogorov condition requires $p>0$, $q>0$, every pair $(X_s,X_t)$ to be measurable for the Borel σ-algebra of the product state space, and $\int d_E(X_s,X_t)^p\,dP≤M d_T(s,t)^q$ for every $s,t$. The integral is the nonnegative extended integral. Both sides take values in $[0,∞]$; if $M=0$ and the time distance is infinite, the product on the right is zero.

## Idea

The estimate controls the $p$th moment of an increment’s distance, not the size of every increment. For a real process on a probability space indexed by $[0,∞)$, the bound with $q>1$ gives a [continuous modification](../kolmogorov-continuity-theorem/exists-continuous-modification.md): a process with continuous paths that agrees with the original almost surely at each fixed time. Making each pair measurable for the Borel σ-algebra of the product topology ensures its distance is measurable. If the state space is second countable and carries its Borel σ-algebra, measurability of each time slice suffices for pair measurability.

## Statements

- [The Kolmogorov condition for a process](the-kolmogorov-condition-for-a-process.md) (`ProbabilityTheory.IsKolmogorovProcess`)
