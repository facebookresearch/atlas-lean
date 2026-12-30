# Feasible temperature spans and heating areas

Fix the data of the parallel-feed model with $n\ge 2$ effects. Let $D=T_0-T_n > 0$ be the available temperature span, $m_i > 0$ the minimum drops and $U_i > 0$ the overall heat transfer coefficients. Define the common heat duty and the positive area parameters by

$$
Q=\lambda\frac{F}{n}\left(1-\frac{x_F}{x_P}\right),\qquad
b_i=\sqrt{Q/U_i}\qquad (1\le i\le n),
$$

where $F$ is the total feed rate, $x_F,x_P$ are the feed and product solids fractions and $\lambda$ is the common latent heat.

The feasible drop vectors are exactly those with $d_i\ge m_i$ for all $i$ and $\sum_{i=1}^n d_i=D$. For each such vector the fresh steam rate $S$, intermediate boiling temperatures and heating areas satisfy

$$
\lambda S=Q,\qquad
T_i=T_0-\sum_{j=1}^i d_j,\qquad
A_i=\frac{b_i^2}{d_i}.
$$

A design exists if and only if $D\ge\sum_{i=1}^n m_i$. At equality the sole feasible vector is $d_i=m_i$ for all $i$.

## Depends on

- [Parallel-feed multiple-effect evaporator](parallel-feed-multiple-effect-evaporator.md)

## Proof depends on

- [Capacity and steam economy of parallel effects](capacity-and-steam-economy-of-parallel-effects.md)

## Expansion

Check both directions of the reduction to drops. Reconstruct a full design from any admissible vector and check the final temperature and heat balances. Treat a shortfall, exact exhaustion and a positive surplus of the available span separately.

## Sources

Derived here from the parallel-feed balances and heat transfer law.
