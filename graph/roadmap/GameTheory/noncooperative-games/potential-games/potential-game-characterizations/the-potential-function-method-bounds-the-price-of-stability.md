# The potential function method bounds the price of stability

Let $G$ be a finite cost game with nonempty strategy sets, social cost $C$ and an exact potential $\Phi$ such that $C(s)/A \le \Phi(s) \le B\, C(s)$ for all profiles $s$, with constants $A > 0$ and $B \in \mathbb{R}$. Then every profile minimizing $\Phi$ is a pure Nash equilibrium $s$ with $C(s) \le AB \cdot C(s^*)$ for every profile $s^*$. If the minimum social cost is positive, the pure Nash price of stability exists and is at most $AB$.

## Proof sketch

A minimizer $s$ of $\Phi$ is a pure Nash equilibrium, and for every profile $s^*$ we get $C(s) \le A \Phi(s) \le A \Phi(s^*) \le AB\, C(s^*)$.

## Expansion

Statement prerequisites:

- [Exact potential](../is-exact-potential.md)
- [Price of stability](../../price-of-anarchy/is-price-of-stability.md)
- [Pure Nash equilibrium](../is-pure-nash.md)

Proof prerequisites:

- [Potential minimisers are Nash equilibria](../is-pure-nash-of-forall-le.md)

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, Theorem 19.13 and its proof (a strategy vector minimizing the potential is a Nash equilibrium of cost at most $AB$ times the minimum cost).

The source assumes $B > 0$; the case of an arbitrary real $B$ is derived here.
