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

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, <https://arxiv.org/abs/1907.09415v6>: Section 15.1, "Mixed states and general measurements", p. 127 (PDF p. 139) ("Applying a unitary $U$ to a pure state $|\phi\rangle$ gives pure state $U|\phi\rangle$. Written in terms of rank-1 density matrices, this corresponds to the map $|\phi\rangle\langle\phi| \mapsto U|\phi\rangle\langle\phi|U^*$.").
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>: Section 2.1.2, equation (2.12), p. 64 (PDF p. 72) (the notion of the pure state $uu^*$), and Section 2.2, Example 2.14, equation (2.50), p. 73 (PDF p. 81) (the notion of a unitary channel $\Phi(X) = U X U^*$).
