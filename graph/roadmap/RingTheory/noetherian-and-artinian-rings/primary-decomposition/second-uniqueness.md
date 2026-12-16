# Second uniqueness theorem for isolated primary components

Let $I=\bigcap_{j=1}^r Q_j$ be a minimal primary decomposition in a commutative ring $A$
with identity. Fix a component whose radical $P=\sqrt{Q_i}$ is minimal among the prime ideals
containing $I$. Under the localization map $\lambda:A\to A_P$, its ideal is recovered as

$$
Q_i=\lambda^{-1}(IA_P).
$$

## Remarks

Mathlib's [Submodule.IsMinimalPrimaryDecomposition.comap_localized₀_eq_iInf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Lasker.lean#L197 "Submodule.IsMinimalPrimaryDecomposition.comap_localized₀_eq_iInf") treats a submodule $N$ of a module $M$ over a commutative ring
with identity and a given minimal primary decomposition of $N$. One selects a finite set of
associated primes of $N$ closed downwards among those primes, and a subset of the components
whose colons $(Q:M)=\{r:rM\subseteq Q\}$, after taking radicals, give exactly the selected primes.
Inverting the elements outside their union and contracting the localized $N$ gives the
intersection of the selected components. Neither the ring nor the module is assumed Noetherian.

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern 2013/14 notes, Proposition 8.34, p. 78 (contraction at a single minimal prime over the ideal).
