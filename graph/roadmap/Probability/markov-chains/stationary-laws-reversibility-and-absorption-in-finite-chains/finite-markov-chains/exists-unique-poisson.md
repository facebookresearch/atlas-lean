# Poisson equations with a reachable boundary

Let $P$ be a stochastic matrix on a finite
state space $X$ and $B$ a set of states such that every state outside $B$ reaches $B$
($P^n(x, b) > 0$ for some $n \in \mathbb{N}$ and $b \in B$). Then for every source
$s : X \to \mathbb{R}$ and boundary values $g : X \to \mathbb{R}$ there is exactly one
$M : X \to \mathbb{R}$ with $M(x) = s(x) + \sum_y P(x, y) M(y)$ for every $x \notin B$ and
$M(b) = g(b)$ for every $b \in B$.

## Sources

- derived here.
