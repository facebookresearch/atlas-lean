# Weighted span with binding temperature drops

Let $n\ge 2$ be an integer, let $m_i,b_i > 0$ for $1\le i\le n$, and let $D > \sum_i m_i$. Take the positive scale $c$ for which $d_i^*=\max\{m_i,c b_i\}$ satisfies $\sum_i d_i^*=D$. Put

$$
w_i=\frac{b_i}{d_i^*},\qquad H=\sum_i b_i w_i,\qquad
B=\{i:d_i^*=m_i\}.
$$

For every real vector of drops with $d_i\ge m_i$ and $\sum_i d_i=D$,

$$
H-\sum_i w_i^2 d_i
=\sum_{i\in B}(c^{-2}-w_i^2)(d_i-m_i)\ge 0.
$$

Here $B$ includes ties $m_i=c b_i$. Sums without an explicit index set run from $1$ to $n$.

## Depends on

- [Existence of a scale for temperature drops subject to minima](exists-scale-for-minimum-temperature-drops.md)
- [Uniqueness of the scale for temperature drops subject to minima](unique-scale-for-minimum-temperature-drops.md)

## Proof depends on

None.

## Expansion

Check the identity by separating the indices where the candidate drop equals its minimum from those where it exceeds the minimum. Verify the sign of each summand, including ties and the case $B=\varnothing$.

## Sources

Derived here for the comparison of heating areas.
