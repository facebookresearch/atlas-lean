# Price of anarchy $(3 + \sqrt5)/2$ for weighted affine congestion games

Consider a weighted
atomic congestion game with finitely many players and resources: player $i$ has a weight $w_i \ge 0$
and a finite set of strategies, each selecting a set of resources; the load $L_e(s)$ of a resource
$e$ at a profile $s$ is the total weight of the players using it, player $i$ pays
$w_i \sum_{e \in s_i} \ell_e(L_e(s))$, and the social cost is
$C(s) = \sum_e L_e(s)\, \ell_e(L_e(s))$. Suppose every latency is affine, $\ell_e(x) = a_e x + b_e$
with $a_e, b_e \ge 0$. Then
1. the game is $(\lambda, \mu)$-smooth with $\lambda = (5 + \sqrt5)/4$ and $\mu = (\sqrt5 - 1)/4$:
   $\sum_i c_i(t_i, s_{-i}) \le \lambda\, C(t) + \mu\, C(s)$ for all profiles $s$ and $t$, where
   $c_i$ is player $i$'s cost; here $\mu < 1$ and
   $\lambda / (1 - \mu) = (3 + \sqrt5)/2 = \varphi^2$ (by `goldenRatio_sq`), with $\varphi$ the
   golden ratio;
2. every pure Nash equilibrium $s$ has $C(s) \le \frac{3 + \sqrt5}{2}\, C(t)$ for every profile $t$;
3. every mixed Nash equilibrium, with the profile drawn from the product of the players' mixed
   strategies, has expected social cost at most $\frac{3 + \sqrt5}{2}\, C(t)$ for every profile $t$;
   and so has every coarse correlated equilibrium;
4. the bound $(3 + \sqrt5)/2$ is attained: in the network with vertices $U$, $V$, $W$, arcs $UV$,
   $UW$, $VW$, $WV$ of latency $x$ and arcs $VU$, $WU$ of latency $0$, let four players of weights
   $\varphi$, $\varphi$, $1$, $1$ route from $U$ to $V$, from $U$ to $W$, from $V$ to $W$ and from
   $W$ to $V$, each by its arc or by its two-arc path. Then all players using their arcs is a
   profile of least social cost, and all players using their two-arc paths is a pure Nash
   equilibrium whose social cost is $\frac{3 + \sqrt5}{2}$ times that least cost;
5. with unit weights the bound is $5/2$: every pure Nash equilibrium $s$ then has
   $C(s) \le \frac52\, C(t)$ for every profile $t$, and so has, in expectation, every mixed Nash
   equilibrium and every coarse correlated equilibrium; in the same network with four players of
   weight $1$, all players using their arcs is a profile of least social cost and all players using
   their two-arc paths is a pure Nash equilibrium whose social cost is $5/2$ times that least cost.

Source's version: the first source's Theorems 3.1 and 3.3 state the upper bound $(3 + \sqrt5)/2$ for
pure and for mixed strategies, with latencies $a_e x + b_e$ and weighted demands; its Theorem 3.4
gives the weighted instance, and its Theorems 3.2 and 3.5 give the bound $5/2$ for unweighted
demands and pure strategies, with the same network. The second source's Theorem 18.23 states the
bound $(3 + \sqrt5)/2$ for atomic instances with affine cost functions, in which each player routes
its own amount of traffic; its Example 18.6 is the unweighted instance, and its Exercise 18.2(a)
asks to modify the players' weights there so that the price of anarchy is $(3 + \sqrt5)/2$. The
smoothness parameters, the bounds for coarse correlated equilibria, and the bound $5/2$ for mixed
Nash equilibria with unit weights are derived here.

## Sources

- Baruch Awerbuch, Yossi Azar and Amir Epstein, "The Price of Routing Unsplittable Flow", *SIAM Journal on Computing* 42(1) (2013), 160–177 (preliminary version in STOC 2005), Theorems 3.1 to 3.5 (numbering of the authors' full version, the version read); Tim Roughgarden, "Routing Games", in *Algorithmic Game Theory*, Cambridge University Press, 2007, Chapter 18, Example 18.6, Theorem 18.23 and Exercise 18.2(a).
