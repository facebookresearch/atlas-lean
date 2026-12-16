# Characterization of the partial trace by the product rule

Let $I$ and $J$ be finite index sets, possibly empty, and let $M_I$ denote the square matrices indexed by $I$ over $\mathbb R$ or $\mathbb C$, with the same scalar field throughout. For $A\in M_I$ and $B\in M_J$, write $A\otimes B\in M_{I\times J}$ for their Kronecker product.

The [partial trace over the first factor](partial-trace-left.md) is the unique linear map $L:M_{I\times J}\to M_J$ such that

$$L(A\otimes B)=\operatorname{tr}(A)\,B\qquad\text{for every }A\in M_I,\ B\in M_J.$$

The [partial trace over the second factor](partial-trace-right.md) is the unique linear map $R:M_{I\times J}\to M_I$ such that

$$R(A\otimes B)=\operatorname{tr}(B)\,A\qquad\text{for every }A\in M_I,\ B\in M_J.$$

## Remarks

- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) (R. de Wolf, *Quantum Computing: Lecture Notes*, v6, §18.3, opening paragraph; J. Watrous, *The Theory of Quantum Information*, §2.1.3, p. 68, (2.30) and (2.32)).
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md); [Right partial trace is adjoint to identity amplification](trace-partial-trace-right-mul.md).

## Related topics

- [Right partial trace preserves positive semidefiniteness](pos-semidef-partial-trace-right.md)
- [Right partial trace of a density matrix has trace one](trace-partial-trace-right-of-trace-eq-on.md)
- [Right partial trace is adjoint to identity amplification](trace-partial-trace-right-mul.md)

## Sources

- J. Watrous, [*The Theory of Quantum Information*](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Cambridge University Press, 2018, §2.1.3, equations (2.32)–(2.34), p. 68, for complex matrices on nonempty finite alphabets (§1.1.1, p. 1). The real and empty-index cases are derived here.
