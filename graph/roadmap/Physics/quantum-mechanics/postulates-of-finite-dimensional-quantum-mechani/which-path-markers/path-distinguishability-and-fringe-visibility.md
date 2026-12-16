# Path distinguishability and fringe visibility

For a two-path state $\sqrt{w_1}\,e_1\otimes m_1+\sqrt{w_2}\,e_2\otimes m_2$ with pure marker states, the fringe visibility $V = 2\sqrt{w_1w_2}\,|\langle m_1,m_2\rangle|$ and the path distinguishability $D = \|w_1|m_1\rangle\langle m_1|-w_2|m_2\rangle\langle m_2|\|_1 = \sqrt{1-4w_1w_2|\langle m_1,m_2\rangle|^2}$ satisfy $D^2+V^2 = 1$ and $|w_1-w_2|\le D$.

Let $e_1,e_2$ be orthonormal path states, $w_1,w_2\ge0$ with $w_1+w_2 = 1$, and $m_1,m_2$ unit marker vectors; put $c = \langle m_2,m_1\rangle$ and $\Psi = \sqrt{w_1}\,e_1\otimes m_1+\sqrt{w_2}\,e_2\otimes m_2$. Then:

1. The [reduced path state](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) is $\rho = \begin{pmatrix}w_1&\sqrt{w_1w_2}\,c\\\sqrt{w_1w_2}\,\bar c&w_2\end{pmatrix}$; define $V = 2|\rho_{12}| = 2\sqrt{w_1w_2}\,|c|$.
2. With the [trace norm](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md), $D := \|w_1|m_1\rangle\langle m_1|-w_2|m_2\rangle\langle m_2|\|_1 = \sqrt{1-4w_1w_2|c|^2}$.
3. $D^2+V^2 = 1$, and the predictability $P = |w_1-w_2|$ satisfies $P\le D$, with equality iff $|c| = 1$ or $w_1w_2 = 0$.
4. If the path states propagate to detector-cell amplitudes $\chi_j(x) = \sqrt{f(x)}\,e^{i\phi_j(x)}$ with a common profile $f>0$, so that $\psi_j = \sqrt{w_j}\,\chi_j$ on [the marker page](two-path-detection-probability-with-a-which-path-marker.md), then $P(x)/f(x) = 1+V\cos(\phi_1(x)-\phi_2(x)+\arg c)$; where $\phi_1-\phi_2$ runs over a full period, this ratio has Michelson visibility exactly $V$.

By the [Holevo–Helstrom theorem](../../../../QuantumInformation/quantum-operations/holevohelstrom-theorem.md), $(1+D)/2$ is the best probability of identifying the path by measuring the marker; so full which-path knowledge ($D = 1$) forces $V = 0$, and $V = 1$ forces $D = 0$. For mixed marker states Englert's inequality $D^2+V^2\le1$ holds instead of the equality.

## Depends on

- [Two-path detection probability with a which-path marker](two-path-detection-probability-with-a-which-path-marker.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Trace norm and trace distance](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Trace norm and trace distance](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Two-path detection probability with a which-path marker](two-path-detection-probability-with-a-which-path-marker.md)

## Expansion

Item 1 is the partial trace over the marker. For item 2, $A = w_1|m_1\rangle\langle m_1|-w_2|m_2\rangle\langle m_2|$ has rank at most $2$, trace $w_1-w_2$ and, on the span of $m_1,m_2$, determinant $-w_1w_2(1-|c|^2)\le0$, so its eigenvalues have opposite signs (or one vanishes) and $\|A\|_1 = \sqrt{(w_1-w_2)^2+4w_1w_2(1-|c|^2)} = \sqrt{1-4w_1w_2|c|^2}$. Item 3 follows, and $P^2 = 1-4w_1w_2\le D^2$. Item 4 substitutes the given waves into item 1 of the marker page and maximises and minimises over the phase.

## Sources

- B.-G. Englert, Fringe Visibility and Which-Way Information: An Inequality, *Physical Review Letters* 77 (1996) 2154–2157, [doi:10.1103/PhysRevLett.77.2154](https://doi.org/10.1103/PhysRevLett.77.2154).
- W. K. Wootters and W. H. Zurek, Complementarity in the double-slit experiment: Quantum nonseparability and a quantitative statement of Bohr's principle, *Physical Review D* 19 (1979) 473–484, [doi:10.1103/PhysRevD.19.473](https://doi.org/10.1103/PhysRevD.19.473).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Vol. III, Sec. 1-6: [chapter page](https://www.feynmanlectures.caltech.edu/III_01.html).
