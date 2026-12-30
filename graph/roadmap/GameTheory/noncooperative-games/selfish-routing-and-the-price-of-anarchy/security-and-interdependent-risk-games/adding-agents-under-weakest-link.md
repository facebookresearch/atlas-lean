# Adding agents under weakest link

Consider two weakest-link games on finite nonempty agent sets $I$ and $I'$ with decidable equality. Both use the same nondecreasing reliability function $P:\mathbb R\to[0,1]$, strictly concave and differentiable on $[0,\infty)$, with a right derivative at zero. In the first game each agent $i$ chooses a real effort $x_i\ge 0$ to minimise

$$
v_i\left(1-P\left(\min_{j\in I}x_j\right)\right)+c_i x_i.
$$

The second game uses the same rule with primed quantities. All benefits and unit costs in both games are positive reals. Let $e:I\to I'$ be an injection with $v'_{e(i)}=v_i$ and $c'_{e(i)}=c_i$ for every $i\in I$. This includes the identity embedding of a game into itself.

For each $i\in I$, let $\bar x_i$ minimise $v_i(1-P(t))+c_i t$ over real $t\ge 0$, and put $m=\min_{i\in I}\bar x_i$. Then the common effort profile $x_i=m$ for all $i\in I$ is a pure Nash equilibrium of the first game: no agent can lower its cost by changing its effort alone. Every pure Nash equilibrium $x'$ of the second game satisfies

$$
P\left(\min_{j\in I'} x'_j\right)\le P(m).
$$

## Sources

- Hal R. Varian, "System Reliability and Free Riding", Economics of Information Security, Springer, 2004; author's copy of November 30, 2004: §3.2 and §5 (Fact 5). For agents with equal benefits, Varian takes the largest weakest-link equilibrium as the outcome and reports that adding agents does not raise reliability. The case of unequal benefits is derived here and proved in the linked declaration.
