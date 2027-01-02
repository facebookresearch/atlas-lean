# Minimum heating area of a parallel-feed multiple-effect evaporator

Consider the parallel-feed model with $n\ge 2$ effects, feed rate $F > 0$, solids fractions $0 < x_F < x_P \le 1$, common latent heat $\lambda > 0$, fixed coefficients $U_i > 0$ and minimum temperature drops $m_i > 0$. Let $D=T_0-T_n > 0$ be the span from the steam condensation temperature to the last boiling temperature. Assume $D > \sum_{i=1}^n m_i$.

Write $S=(F/n)(1-x_F/x_P)$ for the fresh steam rate. Set $Q=\lambda S$ and $b_i=\sqrt{Q/U_i}$. Let $c > 0$ be the unique solution of

$$
\sum_{i=1}^n\max\{m_i,c b_i\}=D.
$$

Among feasible designs, the unique vector of drops minimizing the total heating area is $d_i^*=\max\{m_i,c b_i\}$ for $1\le i\le n$. The minimum is

$$
\min\sum_{i=1}^n A_i
=\sum_{i=1}^n\frac{b_i^2}{d_i^*}.
$$

The [feasibility criterion](temperature-span-and-heating-areas.md) covers the cases of insufficient span and exact equality with the sum of the minima.

## Depends on

- [Parallel-feed multiple-effect evaporator](parallel-feed-multiple-effect-evaporator.md)
- [Existence of a scale for temperature drops subject to minima](exists-scale-for-minimum-temperature-drops.md)
- [Uniqueness of the scale for temperature drops subject to minima](unique-scale-for-minimum-temperature-drops.md)

## Proof depends on

- [Capacity and steam economy of parallel effects](capacity-and-steam-economy-of-parallel-effects.md)
- [Feasible temperature spans and heating areas](temperature-span-and-heating-areas.md)
- [Area bound and equality for temperature drops](area-bound-and-equality-for-temperature-drops.md)

## Expansion

Check that the proposed drops determine a feasible design with the required duty in every effect. Identify its total area with the bound and check that equality forces the same drops in any minimizing design.

## Sources

Derived here for the [parallel-feed model](parallel-feed-multiple-effect-evaporator.md).
