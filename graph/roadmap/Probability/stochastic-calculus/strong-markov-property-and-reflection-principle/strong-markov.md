# Strong Markov property of Brownian motion

Let `B` be a Brownian motion with continuous
paths and measurable coordinates, and `T` a stopping time of its natural filtration with
`P(T < ∞) > 0`. Conditionally on `{T < ∞}`, the process `B^{(T)}_t = B_{T + t} - B_T` is a
Brownian motion independent of the σ-algebra `F_T` of events prior to `T`.

## Informally uses

- [Conditional expectation of a future path functional](../markov-property-of-processes-with-independent-in/independent-increments-cond-exp.md):
  the simple Markov property at deterministic times, applied at the dyadic approximations
  $T_n = \lceil 2^n T \rceil / 2^n$ of $T$, which decrease to $T$; path continuity passes to the limit.

## Sources

- J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*, [Théorème 14.5.1, pp. 230–231](https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/IPPA2.pdf#page=230).
