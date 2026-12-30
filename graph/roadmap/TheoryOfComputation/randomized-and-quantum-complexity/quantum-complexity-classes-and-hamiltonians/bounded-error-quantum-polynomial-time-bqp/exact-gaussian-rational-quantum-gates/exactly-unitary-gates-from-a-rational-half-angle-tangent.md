# Exactly unitary gates from a rational half-angle tangent

For a rational number $s$ let

$$
u(s) = \frac{(1 + i s)^2}{1 + s^2} = \frac{1 - s^2}{1 + s^2} + i\, \frac{2 s}{1 + s^2} ,
$$

and let $c$ and $\sigma$ be the real and the imaginary part of $u(s)$. The matrices

$$
R(s) = \begin{pmatrix} c & \sigma \\ \sigma & -c \end{pmatrix}, \qquad P(s) = \operatorname{diag}(1, 1, 1, u(s))
$$

have entries in $\mathbb Q(i)$ and are exactly unitary. In the operator norm, with the [Hadamard matrix](hadamard.md) $H$ and for $-\pi < \theta < \pi$,

$$
\lVert P(s) - \operatorname{diag}(1, 1, 1, e^{i \theta}) \rVert = |u(s) - e^{i \theta}| \le 2\, \bigl| s - \tan(\theta / 2) \bigr| , \qquad
\lVert R(s) - H \rVert = |u(s) - e^{i \pi / 4}| \le 2\, \bigl| s - \tan(\pi / 8) \bigr| .
$$

If $s = p / q$ with integers $p$ and $q > 0$, then unitarity is the identity $(q^2 - p^2)^2 + (2 p q)^2 = (q^2 + p^2)^2$, and all entries are fractions with the denominator $q^2 + p^2$.

## Depends on

- [The Hadamard matrix](hadamard.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the bound of the difference of two values of the arctangent
- [Unitarity of a diagonal matrix](../diagonal-mem-unitary.md)

## Expansion

A good expansion writes $u(s) = e^{2 i \arctan s}$, and computes the two operator norms from the square of the difference matrix.

## Related topics

- [Exactly unitary Gaussian-rational approximations of 1- and 2-qubit gates](../exactly-unitary-gaussian-rational-approximations-of-1-and-2.md)
- [Snapping approximate values to exact Gaussian-rational unitaries](../snapping-approximate-values-to-exact-gaussian-rational-unita.md)

## Sources

- ATLAS, [The Hadamard matrix](hadamard.md), for the definition only. The main result is derived here.
