# Berta–Christandl–Colbeck–Renes–Renner: the uncertainty principle in the presence of quantum memory

Berta, Christandl, Colbeck, Renes and Renner proved an entropic uncertainty relation for two measurements when the observer holds quantum side information: the bound is shifted by the conditional entropy of the system given the memory, which can be negative for entangled states.

**Theorem (Berta–Christandl–Colbeck–Renes–Renner, 2010).** Let $\rho_{AB}$ be a state on finite-dimensional systems $A$ and $B$, and let $\{|x\rangle\}$ and $\{|z\rangle\}$ be two orthonormal bases of $A$ with maximal overlap $c = \max_{x, z} |\langle x | z\rangle|^2$. Measuring $A$ in these bases gives the classical-quantum states $\rho_{XB} = \sum_x |x\rangle\langle x| \otimes \mathrm{tr}_A\bigl((|x\rangle\langle x| \otimes I_B)\rho_{AB}\bigr)$ and $\rho_{ZB}$, defined in the same way. With conditional von Neumann entropies $H(A|B) = H(AB) - H(B)$ in bits (logarithms to base $2$, $0 \log 0 = 0$),

$$
H(X|B) + H(Z|B) \ge \log_2 \frac{1}{c} + H(A|B).
$$

The term $H(A|B)$ can be negative, and this happens only for entangled $\rho_{AB}$; not every entangled state has negative conditional entropy. If $\dim A = \dim B = d$, $\rho_{AB}$ is maximally entangled and the bases are mutually unbiased ($c = 1/d$), the right-hand side is $0$. If $B$ is trivial, the bound reads $H(X) + H(Z) \ge \log_2(1/c) + H(A)$. For mixed $\rho_A$ this strengthens the Maassen–Uffink relation $H(X) + H(Z) \ge \log_2(1/c)$ by the term $H(A) \ge 0$.

## Expansion

Take a purification $\rho_{ABE}$. The relation is equivalent to the tripartite form $H(X|B) + H(Z|E) \ge \log_2(1/c)$ for pure $\rho_{ABE}$, by the duality of conditional entropy for pure states, applied to the measured system. The tripartite form is proved by writing $H(Z|E)$ and $H(X|B)$ as relative entropies with respect to suitable operators. One then applies monotonicity of relative entropy under the measurement channel, and bounds the resulting operator inequality by the overlap $c$.

Key unstated prerequisites needed before this node is ready for formalization:

- Conditional von Neumann entropy, its duality for pure tripartite states and its possible negativity.
- Classical-quantum states produced by a basis measurement.
- Monotonicity of quantum relative entropy under channels (data processing), including for unnormalized second arguments.
- The Maassen–Uffink uncertainty relation, which the case of trivial $B$ strengthens.

## Depends on

- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Classical-quantum states](../classical-quantum-information/classical-quantum-state.md)

## Proof depends on

- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../classical-quantum-information/von-neumann-entropy-properties.md)
- [Classical-quantum states](../classical-quantum-information/classical-quantum-state.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Data processing for quantum relative entropy under Kraus channels](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-kraus-data-processing.md)

## Sources

- M. Berta, M. Christandl, R. Colbeck, J. M. Renes and R. Renner, “The uncertainty principle in the presence of quantum memory”, *Nature Physics* 6(9) (2010), 659–662, [doi:10.1038/nphys1734](https://doi.org/10.1038/nphys1734) (the uncertainty relation with quantum memory, the main result of the letter, with its tripartite form and proof in the Supplementary Information).
