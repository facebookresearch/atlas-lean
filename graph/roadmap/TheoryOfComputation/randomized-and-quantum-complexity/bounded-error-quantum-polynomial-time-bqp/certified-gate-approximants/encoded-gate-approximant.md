# Constructing an encoded gate approximant

The construction problem takes a finite description of a target $U$ and a positive rational tolerance $\varepsilon$. The targets include the Hadamard matrix $H$, the phase gate $R_k=\operatorname{diag}(1,z_k)$, and its controlled version $\operatorname{diag}(1,1,1,z_k)$, where $z_k=e^{2\pi i/2^k}$ and $k$ is a nonnegative integer. The description specifies the gate, not a list of rounded target entries.

For each input, construct a matrix $A$ of the same dimension as $U$ by giving the real and imaginary parts of each entry as rationals. The two requirements are distinct:

$$
 A^*A=I,\qquad \|A-U\|_{\mathrm{op}}\le\varepsilon.
$$

Here $A^*$ is the conjugate transpose. For use in an $N$-qubit register, specify the placement of a one-qubit gate on a pair of wires, acting as the identity on the other wire. The two-qubit output must give positions $i<j<N$ and the entries of the resulting $4\times4$ matrix in row-major order.

## Depends on

- [The Hadamard matrix](../exact-gaussian-rational-quantum-gates/hadamard.md)
- [Controlled phase rotation](../../../../QuantumInformation/quantum-operations/quantum-fourier-transform/controlled-r.md)
- [Operator-norm distance between quantum gates](operator-norm-gate-distance.md)
- [Applying a one-qubit matrix to the first wire](../exact-gaussian-rational-quantum-gates/on-low.md)
- [Applying a one-qubit matrix to the second wire](../exact-gaussian-rational-quantum-gates/on-high.md)
- [Encoded 2-local quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate.md)
- [Well-formed quantum gate](../../../complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md)

## Proof depends on

- [Certified rational approximation of the target constants](../certified-rational-approximation-of-cos-sin-and-1-sqrt-2.md)
- [Snapping approximate values to exact Gaussian-rational unitaries](../snapping-approximate-values-to-exact-gaussian-rational-unita.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/pdf/1907.09415v6), §§2.2 and 4.5 (gate-set background and target gates).
- [Encoded gate and well-formedness specifications](https://github.com/facebookresearch/atlas-lean/blob/0a3262c2d5f999b89429855d34fcad5fc42e3f49/CSLibExt/Computability/Complexity/Classes.lean#L1132-L1176) (decoding the output).
