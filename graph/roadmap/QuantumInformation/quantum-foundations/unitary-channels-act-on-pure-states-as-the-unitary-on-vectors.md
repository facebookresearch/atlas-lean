# Unitary channels act on pure states as the unitary on vectors

Let $\mathcal{X}$ be a finite-dimensional complex Euclidean space, $u \in \mathcal{X}$ a unit vector and $U$ a unitary operator on $\mathcal{X}$, and write $uu^* = |u\rangle\langle u|$ for the pure state of $u$. Then

$$(Uu)(Uu)^* = U (uu^*) U^*,$$

so the [unitary evolution](unitary-evolution-and-elementary-gates.md) $X \mapsto U X U^*$ of density operators sends the pure state of $u$ to the pure state of $Uu$.

## Depends on

- [Unitary evolution and elementary gates](unitary-evolution-and-elementary-gates.md)
- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

None.

## Proof sketch

Since $(Uu)^* = u^* U^*$, we get $(Uu)(Uu)^* = U u u^* U^*$.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>: Section 2.1.2, equation (2.12) (pure states $uu^*$), and Section 2.2, Example 2.14, equation (2.50) (unitary channels $\Phi(X) = U X U^*$).
