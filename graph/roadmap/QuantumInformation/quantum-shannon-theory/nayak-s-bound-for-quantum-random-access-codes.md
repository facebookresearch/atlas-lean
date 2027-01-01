# Nayak's bound for quantum random access codes

Suppose $n$-bit strings $x$ are encoded into states $\rho_x$ of $m$ qubits such that, for every $i$, the bit
$x_i$ can be recovered from $\rho_x$ with success probability at least $p \ge 1/2$, averaged over uniformly random $x$ and the randomness of the measurement. Then

$$m \ge (1 - H(p))\, n,$$

where $H$ is the binary entropy function.

## Expansion


The linked pages give the code definition, its per-coordinate information vector, and the bound on the sum of its entries. For the binary specialization, apply the binary Fano inequality to each coordinate’s success probability averaged over the uniform input and the decoder’s measurement. Prove or link the fact that binary entropy is decreasing on $[1/2,1]$ to pass from these coordinate-specific probabilities to the common lower bound $p$, as in Watrous, Corollary 5.55, p. 306.

## Depends on

- [Binary entropy in bits](../../InformationTheory/error-correcting-codes/hamming-space-bounds/asymptotic-bounds-and-linear-code-existence/asymptotic-binary-code-rate/binary-entropy-bits.md)
- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Quantum random access codes](quantum-random-access-codes.md)

## Proof depends on

- [Holevo's theorem](holevo-s-theorem.md)
- [Fano's inequality, general form](../../InformationTheory/information-inequalities/fano-s-inequality/fano-inequality-general.md)
- [Binary Fano inequality with zero probabilities](binary-fano-inequality-with-zero-probabilities.md)
- [Holevo information as classical-quantum mutual information and its bounds](classical-quantum-information/holevo-information-properties.md)
- [Information revealed by a quantum random access code](quantum-random-access-code-information-vector.md)
- [Total information bound for quantum random access codes](total-information-bound-for-quantum-random-access-codes.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §15.2, Theorem 4. <https://arxiv.org/pdf/1907.09415v6>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 5.53. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.3, Lemma 5.54 and Corollary 5.55, pp. 303–306. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
