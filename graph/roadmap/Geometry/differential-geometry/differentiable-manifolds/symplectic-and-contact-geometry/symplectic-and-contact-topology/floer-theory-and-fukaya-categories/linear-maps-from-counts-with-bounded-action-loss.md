# Linear maps over the Novikov ring from counts with bounded loss of action

Let $X$ and $Y$ be graded action sets over $(\Gamma, \omega, c)$, and let $C(X)$ and $C(Y)$ be their [modules of sums that are finite below every action level](sums-finite-below-every-action-level.md) over the Novikov ring $\Lambda$ with coefficients in a field $\mathbb K$. A *count* from $X$ to $Y$ of degree $d \in \mathbb Z$ with loss of action at most $\delta \ge 0$ is a function $n \colon Y \times X \to \mathbb K$ such that

1. if $n(y, x) \ne 0$, then $\mathcal A(y) \ge \mathcal A(x) - \delta$ and $|y| = |x| + d$;
2. for every $x \in X$ and $C \in \mathbb R$ there are only finitely many $y$ with $n(y, x) \ne 0$ and $\mathcal A(y) \le C$;
3. $n(e^A y, e^A x) = n(y, x)$ for all $A \in \Gamma$.

Then

$$
T_n \Bigl( \sum_{x \in X} c_x x \Bigr) = \sum_{y \in Y} \Bigl( \sum_{x \in X} n(y, x)\, c_x \Bigr) y
$$

is a well-defined $\Lambda$-linear map $T_n \colon C(X) \to C(Y)$ with $T_n(C_k(X)) \subseteq C_{k + d}(Y)$, and it determines $n$.

If $n'$ is a count from $Y$ to $Z$ of degree $d'$ with loss of action at most $\delta'$, then

$$
(n' n)(z, x) = \sum_{y \in Y} n'(z, y)\, n(y, x)
$$

is a finite sum for all $z$ and $x$, it defines a count from $X$ to $Z$ of degree $d + d'$ with loss of action at most $\delta + \delta'$, and $T_{n'} T_n = T_{n' n}$.

Consequently:

- a count $n$ from $X$ to $X$ of degree $-1$ defines a differential, $T_n \circ T_n = 0$, if and only if $\sum_y n(z, y)\, n(y, x) = 0$ for all $x, z \in X$;
- for two such differentials, given by $n_X$ and $n_Y$, a count $m$ from $X$ to $Y$ of degree $0$ defines a chain map if and only if $n_Y m = m\, n_X$;
- a count $h$ from $X$ to $Y$ of degree $1$ defines a chain homotopy between the chain maps of $m$ and $m'$ if and only if $m - m' = n_Y h + h\, n_X$.

## Depends on

- [Sums that are finite below every action level form a free module over the Novikov ring](sums-finite-below-every-action-level.md)

## Expansion

A good expansion first shows that the double sums which occur have only finitely many terms that are not zero, and then compares coefficients.

## Sources

- ATLAS, [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md), for the coefficient ring only. Counts are defined here, and the main result is derived here.
