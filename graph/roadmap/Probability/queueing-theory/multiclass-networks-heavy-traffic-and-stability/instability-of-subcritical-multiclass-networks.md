# Instability of subcritical multiclass queueing networks

Multiclass queueing networks can be unstable even when every station's nominal load is strictly below one, under priority or first-in-first-out service.

**Theorem (instability of subcritical multiclass networks).** There exist open multiclass queueing networks with two single-server stations, deterministic routing, Poisson arrivals and exponential service times, in which the nominal load $\rho_j=\sum_{k\in C(j)}\lambda_km_k$ of each station $j$ (sum over classes served at $j$ of arrival rate times mean service time) is strictly less than one, but which are unstable under a static buffer priority discipline (Rybko–Stolyar, Kumar–Seidman): the total number of customers tends to infinity almost surely from every initial state. Moreover (Bramson), there exist two-station networks with deterministic routing, Poisson arrivals and exponential service times with $\rho_j<1$ for both stations that are unstable under the first-in-first-out discipline.

## Expansion

Describe the Kumar-Seidman and Rybko-Stolyar two-station reentrant networks and their priority disciplines. Analyse the corresponding fluid models and show that the fluid solution started from a nonzero state grows geometrically over successive cycles because of a virtual-station constraint violated when the sum of the loads of the two high-priority classes exceeds one. Transfer fluid instability to almost sure divergence of the stochastic network by a law of large numbers over cycles. For FIFO, use Bramson's network with many classes and a careful cycle analysis.

## Depends on

- [Open Jackson network with single servers](../product-form-networks/open-jackson-network.md)

## Proof depends on

- [Functional law of large numbers for the unit Poisson process](../../point-processes/poisson-processes/functional-lln-and-clt-for-the-unit-poisson-proc.md)
- [Dai's fluid-limit criterion for stability of multiclass networks](dai-fluid-limit-stability.md)

## Sources

- M. Bramson, Instability of FIFO queueing networks, Annals of Applied Probability 4 (1994), 414-431, <https://doi.org/10.1214/aoap/1177005066>.
- M. Bramson, Stability of Queueing Networks, Lecture Notes in Mathematics 1950, Springer (2008), Chapter 3, <https://doi.org/10.1007/978-3-540-68896-9>.
