# Quadratic error reduction under concatenation

Let $c>0$ be real and let $p_0,p_1,\ldots$ be nonnegative real numbers.
If $p_{j+1}\le c p_j^2$ for each integer $j\ge 0$, then at every integer level
$k\ge 0$ the error $p_k$ is at most $(c p_0)^{2^k}/c$.

## Idea

Scale the error by $c$. The bound for one step becomes $c p_{j+1}\le (c p_j)^2$.
Each squaring doubles the exponent in the bound, so a scaled initial error below
one gives a rapidly decreasing upper bound. To find a sufficient depth for a
positive target below $1/c$, take logarithms twice when $p_0>0$.

## Statements

- [Error recursion for concatenated fault-tolerant codes](concatenated-error-le.md)
- [Sufficient concatenation depth for a target error](concatenated-error-le-of-depth.md)
- [Growth of the sufficient concatenation depth](concatenated-error-depth-is-big-o.md)
- [Zero error at every concatenation level](concatenated-error-eq-zero.md)
- [A target met without concatenation](concatenated-error-initial-le.md)
