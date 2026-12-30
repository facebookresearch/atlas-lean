# Total mass of the point atoms

Let $\mu$ be a finite positive measure on a measurable space $X$ in which every
singleton is measurable. Write $m_x=\mu(\{x\})$ and $A=\{x\in X:m_x>0\}$.
Then $A$ is at most countable and

$$
\sum_{x\in A}m_x=\mu(A)\le\mu(X),\qquad
\sum_{x\in A}m_x^2\le\mu(X)^2.
$$

Only atoms consisting of a single point are counted here.

## Depends on

- [Measure](measure.md)

## Proof depends on

- [Finite additivity of a measure](measure-bi-union-finset.md)
- [Monotonicity of a measure](measure-mono.md)

## Expansion

Bound the number of points of mass at least $1/n$ for $n\ge1$, then apply countable
additivity to the resulting set of points, including the empty case.

## Sources

Derived from finite and countable additivity and monotonicity of a measure.
