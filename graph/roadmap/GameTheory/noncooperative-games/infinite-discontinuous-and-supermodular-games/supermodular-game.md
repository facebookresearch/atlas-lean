# Supermodular game

A partially ordered set $(L,\le)$ is a lattice if every two elements $x,y$ have a least upper bound $x\vee y$ and a greatest lower bound $x\wedge y$; it is a complete lattice if every nonempty subset has a supremum and an infimum in $L$. A product of lattices is ordered coordinatewise. For $a\le b$ in $L$, the order interval is $[a,b]=\lbrace x\in L : a\le x\le b\rbrace$.

A function $f\colon L\to\mathbb{R}$ on a complete lattice is order upper semicontinuous if, along every chain $C\subseteq L$, the limit superior of $f(x)$ as $x$ increases in $C$ to $\sup C$ is at most $f(\sup C)$, and the limit superior of $f(x)$ as $x$ decreases in $C$ to $\inf C$ is at most $f(\inf C)$; it is order continuous if both $f$ and $-f$ are order upper semicontinuous. A function $f$ on a lattice is supermodular if $f(x\vee y)+f(x\wedge y)\ge f(x)+f(y)$ for all $x,y$.

Let $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$ be a strategic game with finite player set $N$, and write $s=(s_i,s_{-i})$. The payoff $u_i$ has increasing differences in $(s_i,s_{-i})$ if for all $s_i'\ge s_i$ and $s_{-i}'\ge s_{-i}$

$$
u_i(s_i',s_{-i}')-u_i(s_i,s_{-i}')\ge u_i(s_i',s_{-i})-u_i(s_i,s_{-i}).
$$

The game $G$ is a supermodular game if every $S_i$ is a nonempty complete lattice and every $u_i\colon S\to\mathbb{R}$ is bounded above, order upper semicontinuous in $s_i$ for each fixed $s_{-i}$, order continuous in $s_{-i}$ for each fixed $s_i$, supermodular in $s_i$ for each fixed $s_{-i}$, and has increasing differences in $(s_i,s_{-i})$, where $S_{-i}=\prod_{j\ne i}S_j$ carries the product order.

Milgrom and Roberts also allow payoffs with the value $-\infty$, which encode restrictions on a player's own strategies; this page uses real-valued payoffs.

## Depends on

- [Strategic Game](../../not-yet-classified/part-02/strategic-game/strategic-game.md)

## Sources

- Paul Milgrom and John Roberts, "Rationalizability, Learning, and Equilibrium in Games with Strategic Complementarities", *Econometrica* 58(6):1255–1277, 1990, [doi:10.2307/2938316](https://doi.org/10.2307/2938316), Section 1 (lattices, order continuity and supermodularity, pp. 1260–1263) and Section 2, conditions (A1)–(A4), p. 1264.
