# Completely bounded trace norm

Let $\mathcal X$ and $\mathcal Y$ be finite-dimensional complex inner product spaces. Write $\lVert A \rVert_1$ for the [trace norm](trace-norm-and-trace-distance.md) of a
[linear map](../../../Algebra/modules/linear-map.md) $A$ from $\mathcal X$ to $\mathcal Y$. For a linear map $\Phi$ from the operators on
$\mathcal X$ to the operators on $\mathcal Y$, the induced trace norm is

$$\lVert \Phi \rVert_1 = \max \{ \lVert \Phi(X) \rVert_1 : X \text{ an operator on } \mathcal X,\ \lVert X \rVert_1 \le 1 \},$$

and the completely bounded trace norm is

$$\lVert \Phi \rVert_\diamond = \lVert \Phi \otimes \mathrm{id} \rVert_1,$$

the induced trace norm of $\Phi$ tensored with the identity map on the operators on $\mathcal X$.

## Depends on

- [Trace norm and trace distance](trace-norm-and-trace-distance.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Proof depends on

None.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 1.1.3, Definition 3.37, (3.232), and Definition 3.43, (3.256). <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
