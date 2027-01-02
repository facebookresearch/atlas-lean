# Existence of a scale for temperature drops subject to minima

Let $n \ge 2$ be an integer, and for $1 \le i \le n$ let $m_i, b_i > 0$ be real
numbers. Suppose the available temperature span satisfies $D > \sum_{i=1}^n m_i$,
and define

$$
S(c) = \sum_{i=1}^n \max\{m_i, c b_i\} \qquad (c \ge 0).
$$

Then $S$ is continuous on $[0, \infty)$, satisfies $S(0) = \sum_{i=1}^n m_i < D$,
and at $c_1 = D / b_1 > 0$ satisfies $S(c_1) \ge c_1 b_1 = D$. Consequently there
exists a real $c > 0$ such that

$$
\sum_{i=1}^n \max\{m_i, c b_i\} = D.
$$

On the initial interval $[0, \min_i (m_i / b_i)]$ the function $S$ is constant and
equal to $\sum_{i=1}^n m_i$, so any solution necessarily satisfies $c > 0$.

## Depends on

None.

## Proof depends on

- [Intermediate values on a preconnected domain](../../../Topology/ordered-topological-spaces/intermediate-value-theorem/intermediate-values-on-a-preconnected-domain.md)

## Sources

- Derived here for the temperature allocation problem.
