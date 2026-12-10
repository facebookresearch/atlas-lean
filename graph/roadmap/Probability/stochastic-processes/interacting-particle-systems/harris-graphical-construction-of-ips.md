# Harris graphical construction of interacting particle systems

On a bounded-degree graph $G$, finite-range interacting particle systems with uniformly bounded local rates can be constructed simultaneously for all initial states from independent Poisson clock processes via Harris's percolation breakup of space-time.

Let $G = (S, E)$ be a countable graph of uniformly bounded maximum degree $\Delta_{\max} < \infty$. Consider a finite-range interacting particle system on $\{0, 1\}^S$ specified at each site $x \in S$ by at most $K < \infty$ local update maps $\phi_{x, m}$ (a bound uniform over sites) acting on the graph ball $B_R(x)$ of uniform radius $R < \infty$ at uniformly bounded Poisson rates $\lambda_{x, m} \le \Lambda < \infty$, driven by independent Poisson point processes $\mathcal{P}_{x, m}$ on $[0, \infty)$ (the **Harris graphical representation**). Then there exists $t_0 = t_0(\Delta_{\max}, R, \Lambda) > 0$ such that on each slab $[k t_0, (k + 1) t_0]$, almost surely the space-time dependency graph decomposes into finite connected clusters of vertices. Iterating across slabs produces a unique stochastic flow $(\Phi_{s, t})_{0 \le s \le t}$ on $\{0, 1\}^S$ simultaneously coupling all initial configurations and realizing the Feller semigroup.

## Depends on

- [Poisson construction of finite interacting particle systems](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/poisson-construction-of-finite-interacting-particle-systems.md)
- [Liggett's Hille–Yosida construction of infinite-volume interacting particle systems](liggett-feller-semigroup-existence-for-ips.md)

## Proof depends on

- [Poisson construction of finite interacting particle systems](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/poisson-construction-of-finite-interacting-particle-systems.md)
- [Liggett's Hille–Yosida construction of infinite-volume interacting particle systems](liggett-feller-semigroup-existence-for-ips.md)

## Sources

- T. E. Harris, *Nearest-neighbor Markov interaction processes on multidimensional lattices*, Adv. Math. 9 (1972), 66–89, [DOI](https://doi.org/10.1016/0001-8708(72)90030-8).
- T. E. Harris, *Additive set-valued Markov processes and graphical methods*, Ann. Probab. 6 (1978), 355–378, [Project Euclid](https://doi.org/10.1214/aop/1176995523).
- R. Durrett, *Ten lectures on particle systems*, Lecture Notes in Math. 1608, Springer (1995), Section 2, [Springer](https://doi.org/10.1007/BFb0095747).
