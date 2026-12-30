# Adding agents under total effort

Consider two total-effort games on finite nonempty agent sets $I$ and $I'$ with decidable equality. Both use the same nondecreasing reliability function $P:\mathbb R\to[0,1]$, strictly concave and differentiable on $[0,\infty)$, with a right derivative at zero. In the first game each agent $i$ chooses a real effort $x_i\ge 0$ to minimise

$$
v_i\left(1-P\left(\sum_{j\in I}x_j\right)\right)+c_i x_i.
$$

The second game uses the same rule with primed quantities. All benefits and unit costs in both games are positive reals. Let $e:I\to I'$ be an injection with $v'_{e(i)}=v_i$ and $c'_{e(i)}=c_i$ for every $i\in I$. The two sets may have the same size.

Let $x$ and $x'$ be any pure Nash equilibria of the respective games: in each profile no agent can lower its cost by changing its effort alone. Then

$$
P\left(\sum_{i\in I} x_i\right)\le P\left(\sum_{j\in I'} x'_j\right).
$$

## Sources

- Hal R. Varian, "System Reliability and Free Riding", Economics of Information Security, Springer, 2004; author's copy of November 30, 2004: §5 (Fact 5). For agents with equal benefits, Varian reports that adding agents does not lower reliability under total effort. The case of unequal benefits is derived here and proved in the linked declaration.
