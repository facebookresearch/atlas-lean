# Entanglement of formation bounds entanglement cost

Let $\mathcal H_A,\mathcal H_B$ be finite-dimensional complex Hilbert spaces of positive dimensions, and let $\rho$ be a density operator on $\mathcal H_A\otimes\mathcal H_B$.

For a bipartite density operator $\omega$, its entanglement of formation is

$$
E_F(\omega)=\inf_{\{p_i,|\psi_i\rangle\}_{i=1}^{q}}
\sum_{i=1}^{q}p_i S\!\left(\operatorname{Tr}_B|\psi_i\rangle\langle\psi_i|\right),
$$

where $q$ is a positive integer, the vectors $|\psi_i\rangle$ are unit vectors, $p_i\geq0$, $\sum_{i=1}^{q}p_i=1$, and $\omega=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|$. Here $\operatorname{Tr}_B$ is the partial trace over the second subsystem and $S$ is the von Neumann entropy of the reduced density operator, with logarithms to base $2$. Write $E_F^\infty(\rho)=\lim_{n\to\infty}E_F(\rho^{\otimes n})/n$, with $n$ ranging over positive integers (Hayden–Horodecki–Terhal 2001, Theorem 1; authors' open copy, Section 2).

The asymptotic LOCC entanglement cost $E_C(\omega)$ of a bipartite density operator $\omega$ uses inputs $|\Psi_-\rangle\langle\Psi_-|^{\otimes m}$, where $|\Psi_-\rangle$ is the singlet in $\mathbb C^2\otimes\mathbb C^2$ and $m$ is a nonnegative integer counting the input singlets; $m=0$ means no input singlets. Its operational definition is given on [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md). The distance convention is

$$
D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)},\qquad
F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}},
$$

for density operators $\omega,\tau$ on the same Hilbert space; $F$ is square-root fidelity (authors' open copy, arXiv:quant-ph/0008134, Section 2 for the cost definition and Section 1 for the distance).

Suppose a finite ensemble $\{p_i,|\psi_i\rangle\}_{i=1}^{q}$ attains the entanglement of formation of $\rho$, so that

$$
\rho=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|,\qquad
E_F(\rho)=\sum_{i=1}^{q}p_iE_F(|\psi_i\rangle\langle\psi_i|).
$$

Then

$$
E_C(\rho)\leq E_F(\rho).
$$

The hypothesis permits $q=1$ and zero weights. The paragraph immediately following Lemma 2 also states the following bounds, with $k$ ranging over positive integers:

$$
E_C(\rho)\leq\frac{E_F(\rho^{\otimes k})}{k},
\qquad
E_C(\rho)\leq E_F^\infty(\rho).
$$

(Hayden–Horodecki–Terhal 2001, Lemma 2 and the paragraph immediately following Lemma 2)

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Tensor-power additivity of entanglement cost](tensor-power-additivity-of-entanglement-cost.md).
- [Asymptotic reversibility of pure-state entanglement under LOCC (BBPS theorem)](asymptotic-reversibility-for-pure-bipartite-states.md).
- The asymptotic equipartition theorem for the strongly typical set, joint concavity of square-root fidelity, preparation of a convex combination from the same EPR pairs, and the triangle inequality for the Bures distance (authors' open copy, Section 2, proof of Lemma 2).
- Finite optimal ensembles for tensor powers and the regularized limit used in the paragraph immediately following Lemma 2 (authors' open copy, Section 2, Theorem 1 and the paragraph following Lemma 2).

## Expansion

Separate result pages are required for the asymptotic equipartition theorem cited by the source, joint concavity of square-root fidelity, and preparation of convex combinations using the same EPR pairs. The Bures triangle inequality also needs a result page. The BBPS dilution page is linked, but the source's typical-sequence construction and its uniform resource and approximation bounds require coverage.

The proof's typical-probability display and its normalization of the truncated ensemble require clarification. The pure-state case and zero ensemble weights must be covered without the proof's expressions involving logarithms of the weights. The use of finite optimal ensembles for tensor powers and of the regularized limit requires proof coverage. The tensor-power additivity page remains an open proof dependency.

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A: Mathematical and General 34 (2001), no. 35, 6891–6898, Lemma 2 and the paragraph immediately following Lemma 2. <https://doi.org/10.1088/0305-4470/34/35/314>
- Authors' open copy of the same paper, arXiv:quant-ph/0008134, Section 2, Lemma 2 and the paragraph immediately following Lemma 2; Section 1 for the distance convention. <https://arxiv.org/abs/quant-ph/0008134>
