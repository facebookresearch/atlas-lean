# Bouland–Fefferman–Nirkhe–Vazirani: average-case hardness of random-circuit output probabilities

Bouland, Fefferman, Nirkhe and Vazirani gave a worst-to-average-case reduction for exactly computing output probabilities of random quantum circuits: computing them for most circuits drawn from a truncated, perturbed version of the Haar-random circuit ensemble is $\#\mathrm{P}$-hard under randomized reductions.

**Theorem (Bouland–Fefferman–Nirkhe–Vazirani, 2019).** An architecture $\mathcal{A}$ on $n$ qubits is a fixed sequence of $m = \mathrm{poly}(n)$ gate positions, each a pair of qubits; a circuit $C$ over $\mathcal{A}$ assigns a $4 \times 4$ matrix $C_j$ to each position, and $p_0(C) = |\langle 0^n | C_m \cdots C_1 | 0^n \rangle|^2$. Assume that computing $p_0(C)$ to within additive error $2^{-\mathrm{poly}(n)}$ for every unitary circuit $C$ over $\mathcal{A}$ is $\#\mathrm{P}$-hard. For independent Haar-random two-qubit unitaries $H_1, \dots, H_m$, an integer $K \ge 1$ and a real $\theta$, let $h_j = -i \log H_j$ and

$$
H'_j(\theta) = H_j \sum_{\ell = 0}^{K} \frac{(-i h_j \theta)^\ell}{\ell!} ,
$$

and let $C'(\theta)$ be the circuit with gates $C_j H'_j(\theta)$; the gates $H'_j(\theta)$ are truncated Taylor approximations and need not be unitary. Take $K = \mathrm{poly}(n)$, and let $\theta$ range over fixed distinct points $\theta_1, \dots, \theta_k \in [0, 1/\mathrm{poly}(n))$ with $k = 100 mK$. Suppose an oracle $\mathcal{O}$ returns $p_0(C'(\theta))$ exactly with probability at least $8/9$ over the Haar gates $H_j$ and a uniformly random $\theta \in \{\theta_1, \dots, \theta_k\}$, for every circuit $C$ over $\mathcal{A}$. Then there is a probabilistic polynomial-time algorithm with oracle $\mathcal{O}$ that, for every circuit $C$ over $\mathcal{A}$, outputs a $2^{-\mathrm{poly}(n)}$-additive approximation of $p_0(C)$ with probability at least $2/3$. Hence exactly computing $p_0$ on at least an $8/9$ fraction of these truncated perturbed random circuits is $\#\mathrm{P}$-hard under randomized polynomial-time reductions.

The theorem concerns the truncated perturbed distribution, not the unperturbed Haar-random circuit distribution, and the exact computation of one output probability, not sampling. The source relates the perturbed distribution to the Haar distribution separately (its Theorem 12), and its sampling consequence (Theorem 22) is conditional on a conjecture about approximate average-case hardness.

## Expansion

For fixed $H_1, \dots, H_m$, each entry of $C_j H'_j(\theta)$ is a polynomial of degree at most $K$ in $\theta$, so the Feynman path-sum expansion shows that $\langle 0^n | C'(\theta) | 0^n \rangle$ is a polynomial of degree at most $mK$ and $q(\theta) = p_0(C'(\theta))$ a real polynomial of degree at most $2mK$. A counting argument shows that for at least $2/3$ of the choices of $\{H_j\}$, the oracle is correct at at least $2/3$ of the points $\theta_\ell$. For such a choice, the Berlekamp–Welch algorithm applied to the $k = 100mK$ pairs $(\theta_\ell, \mathcal{O}(\theta_\ell))$ recovers $q$ exactly, and the algorithm outputs $q(1)$; repeating with fresh Haar gates $O(1)$ times and taking a majority gives $q(1) = p_0(C'(1))$ with probability at least $2/3$. Since $H'_j(1)$ approximates $H_j e^{-i h_j} = I$, one has $|p_0(C'(1)) - p_0(C)| \le 2^{O(nm)}/(K!)^m$ (the source's Fact 14), which is at most $2^{-\mathrm{poly}(n)}$ for a suitable $K = \mathrm{poly}(n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Worst-case $\#\mathrm{P}$-hardness of approximating $p_0(C)$ to additive error $2^{-\mathrm{poly}(n)}$ on the chosen architecture (the source's Lemma 24 for architectures containing a brickwork pattern).
- The path-sum expansion of circuit amplitudes and the resulting degree bound in $\theta$.
- The Berlekamp–Welch algorithm for polynomials with a minority of wrong values, and the model of exact arithmetic on the oracle's answers.
- The Taylor truncation estimate for $\|H_j e^{-i h_j \theta} - H'_j(\theta)\|$ and its propagation through $m$ gates.

## Depends on

- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Proof depends on

- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)
- [Path-sum expansion of quantum circuit amplitudes](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/path-sum-expansion-of-quantum-circuit-amplitudes.md)

## Sources

- A. Bouland, B. Fefferman, C. Nirkhe and U. Vazirani, “On the complexity and verification of quantum random circuit sampling”, *Nature Physics* 15(2) (2019), 159–163, [doi:10.1038/s41567-018-0318-2](https://doi.org/10.1038/s41567-018-0318-2) (Supplementary Information: Definitions 9–10 ($\theta$-perturbed and $(\theta, K)$-truncated perturbed Haar distributions), Theorem 1 with its proof in Appendix A.3, Theorem 18 (Berlekamp–Welch), Theorem 12, Theorem 22 and Lemma 24; numbering of the author version [arXiv:1803.04402](https://arxiv.org/abs/1803.04402)).
