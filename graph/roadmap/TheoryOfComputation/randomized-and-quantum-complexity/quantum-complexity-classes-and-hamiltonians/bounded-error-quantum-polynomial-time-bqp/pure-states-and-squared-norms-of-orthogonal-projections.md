# Pure states and squared norms of orthogonal projections

Let $\iota$ be a finite index set and $u\in\mathbb C^\iota$ a unit column vector, so that $\sum_{i\in\iota}|u_i|^2=1$. Write $B^*$ for the conjugate transpose of a matrix $B$ and $\rho=uu^*$ for the corresponding pure state.

Let $E$ be an orthogonal projection on $\mathbb C^\iota$, meaning that $E^*=E$ and $E^2=E$. The probability of the outcome with effect $E$ in a projective measurement of $\rho$ is

$$
\operatorname{Tr}(E\rho)=u^*Eu=\lVert Eu\rVert_2^2.
$$

Here $\lVert v\rVert_2^2=\sum_{i\in\iota}|v_i|^2$. In particular, this formula applies to each outcome $a$ of a finite projective measurement with effects $(E_a)_{a\in A}$ by taking $E=E_a$.

## Depends on

- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)

## Proof depends on

- [A row computes one coordinate of the action](../../../../LinearAlgebra/matrix-algebra/the-matrix-action-on-module-valued-columns/a-row-computes-one-coordinate-of-the-action.md)
- [Moving an operator across the inner product](../../../../Analysis/operator-theory/symmetric-operators-on-inner-product-spaces/moving-an-operator-across-the-inner-product.md)

## Sources

- The projection identity is derived here. For the measurement convention: J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Section 2.3 (measurements), <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf> (not read; unverified).
