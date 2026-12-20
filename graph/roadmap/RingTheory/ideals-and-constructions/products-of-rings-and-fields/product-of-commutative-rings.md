# Product of a family of commutative rings

Let $I$ be any index set and let $R_i$ be a commutative ring with identity for each $i\in I$.
The product $\prod_{i\in I}R_i$ is the set of tuples $x=(x_i)_{i\in I}$ with $x_i\in R_i$.
It carries the commutative ring structure with coordinatewise operations:

$$
(x+y)_i=x_i+y_i,\qquad (xy)_i=x_i y_i,\qquad (-x)_i=-x_i.
$$

The zero and identity have coordinates $0_{R_i}$ and $1_{R_i}$, respectively. For $I=\varnothing$
the underlying set consists of the empty tuple alone.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Pi.commRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Pi.lean#L95-L96 "Pi.commRing").
