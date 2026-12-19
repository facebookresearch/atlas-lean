# Convergence to a continuous distribution function is uniform

Let $X_n$, $1 \le n \le \infty$, be real random variables with distribution functions $F_n(x) = P(X_n \le x)$, and write
$X_n \Rightarrow X_\infty$ if $F_n(y) \to F_\infty(y)$ at every point $y$ where $F_\infty$ is continuous. If
$X_n \Rightarrow X_\infty$ and $F_\infty$ is continuous, then $\sup_{x \in \mathbb R} |F_n(x) - F_\infty(x)| \to 0$.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Properties of the distribution function of a random variable](../properties-of-distribution-functions/distribution-function-properties.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.4.1, the discussion following Definition IX.3, p. 639](https://ac.cs.princeton.edu/home/AC.pdf).
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019, Section 3.2, the definition of weak convergence, p. 116, and Exercise 3.2.9, which states the result, p. 124 (version read: the author's January 2019 PDF, whose page numbers are given).
