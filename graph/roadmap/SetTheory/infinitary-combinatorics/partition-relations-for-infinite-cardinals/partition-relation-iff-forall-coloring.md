# Partition arrows can use any ground type of the given cardinality

Let $\kappa$, $\sigma$ and $\rho$ be
cardinals, let $\langle \lambda_\alpha : \alpha < \rho \rangle$ be a sequence of cardinals, let $X$ be
a set with $|X| = \kappa$, and let $C$ be a set of colours with a bijection $d$ from $C$ onto the
set of ordinals below $\rho$. Then the [partition relation](partition-relation.md)
$\kappa \to (\langle \lambda_\alpha : \alpha < \rho \rangle)^\sigma$ holds if and only if
$\rho \neq 0$, $1 \le \sigma \le \lambda_{d(c)} \le \kappa$ for every $c \in C$, and every colouring
$f$ of the subsets of $X$ of cardinality $\sigma$ with colours in $C$ has a colour $c \in C$ and a
set $H \subseteq X$ of cardinality $\lambda_{d(c)}$ such that $f(s) = c$ for every subset
$s \subseteq H$ of cardinality $\sigma$.
