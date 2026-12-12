# Two-path detection probability with a which-path marker

If a particle's two paths are entangled with marker states $m_1,m_2$, the probability of detection in cell $x$, with the marker unread, is $|\psi_1(x)|^2+|\psi_2(x)|^2+2\,\mathrm{Re}(\psi_1(x)\overline{\psi_2(x)}\langle m_2,m_1\rangle)$; orthogonal markers remove the interference term whether or not anyone reads them.

**Setting.** Detector cells form a finite set $X$; the marker space is $\mathbb C^K$ with inner product conjugate-linear in the first slot. Take $\psi_1,\psi_2\in\mathbb C^X$ and unit vectors $m_1,m_2\in\mathbb C^K$ with $\Psi = \sum_{x\in X}e_x\otimes(\psi_1(x)m_1+\psi_2(x)m_2)$ of norm $1$. Detection in cell $x$ is the effect $|e_x\rangle\langle e_x|\otimes I$, so by [the Born rule](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md) its probability is $P(x) = \langle e_x,\rho_Xe_x\rangle$, with $\rho_X$ the [reduced state](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) of $|\Psi\rangle\langle\Psi|$ on $\mathbb C^X$. Then, with $c = \langle m_2,m_1\rangle$:

1. $P(x) = |\psi_1(x)|^2+|\psi_2(x)|^2+2\,\mathrm{Re}\big(\psi_1(x)\overline{\psi_2(x)}\,c\big)$ and $\sum_xP(x) = 1$.
2. Identical markers ($m_1 = m_2$, no record): $P(x) = |\psi_1(x)+\psi_2(x)|^2$.
3. Orthogonal markers ($c = 0$): $P(x) = |\psi_1(x)|^2+|\psi_2(x)|^2$, the same distribution whether the marker is later read, discarded or never touched.
4. Reading the marker in an orthonormal basis $(f_j)$ gives joint probabilities $P(x,j) = |\psi_1(x)\langle f_j,m_1\rangle+\psi_2(x)\langle f_j,m_2\rangle|^2$ with $\sum_jP(x,j) = P(x)$. For orthogonal markers read in a basis containing them, the conditional patterns are $|\psi_1|^2$ and $|\psi_2|^2$ (path known). Read instead in the basis $(m_1\pm m_2)/\sqrt2$, the subsets show fringes and anti-fringes $\tfrac12|\psi_1(x)\pm\psi_2(x)|^2$ whose sum is the fringe-free pattern of item 3.

**Fair comparison.** The single-path patterns enter with weights $\|\psi_j\|^2$, where $\|\psi_1\|^2+\|\psi_2\|^2+2\,\mathrm{Re}(\langle\psi_2,\psi_1\rangle c) = 1$; comparing with the sum of two separately normalised one-slit patterns is correct only after these weights are restored.

## Depends on

- [Positive-operator-valued measurements and the Born rule](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Positive-operator-valued measurements and the Born rule](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Expansion

$P(x) = \|\psi_1(x)m_1+\psi_2(x)m_2\|^2$, which expands to item 1; summing over $x$ gives $\|\Psi\|^2 = 1$. Items 2 and 3 substitute $c = 1$ and $c = 0$. Item 4 applies the Born rule to the product effects $|e_x\rangle\langle e_x|\otimes|f_j\rangle\langle f_j|$, and summing over $j$ uses completeness of $(f_j)$; postselection only partitions the detections and cannot change $P$. The Born rule and the reduced state are measurement postulates of the theory, not consequences of the wave equation; a marker is any degree of freedom correlated with the path, created for instance by a unitary $\psi_j\otimes m_0\mapsto\psi_j\otimes m_j$. With position densities in place of cells the same formulas hold with sums replaced by integrals.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Vol. III, Secs. 1-4 to 1-7: [chapter page](https://www.feynmanlectures.caltech.edu/III_01.html).
- W. K. Wootters and W. H. Zurek, Complementarity in the double-slit experiment: Quantum nonseparability and a quantitative statement of Bohr's principle, *Physical Review D* 19 (1979) 473–484, [doi:10.1103/PhysRevD.19.473](https://doi.org/10.1103/PhysRevD.19.473).
- M. O. Scully, B.-G. Englert and H. Walther, Quantum optical tests of complementarity, *Nature* 351 (1991) 111–116, [doi:10.1038/351111a0](https://doi.org/10.1038/351111a0).
- A. Tonomura, J. Endo, T. Matsuda, T. Kawasaki and H. Ezawa, Demonstration of single-electron buildup of an interference pattern, *American Journal of Physics* 57 (1989) 117–120, [doi:10.1119/1.16104](https://doi.org/10.1119/1.16104).
