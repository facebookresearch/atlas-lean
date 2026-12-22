# Aharonov–Regev theorem: $\mathrm{GapSVP}_{O(\sqrt{n})}$ and $\mathrm{GapCVP}_{O(\sqrt{n})}$ lie in $\mathsf{NP} \cap \mathsf{coNP}$

Approximating the shortest nonzero vector or the closest lattice vector in an $n$-dimensional Euclidean lattice within factor $O(\sqrt{n})$ lies in $\mathsf{NP} \cap \mathsf{coNP}$, showing that neither problem can be $\mathsf{NP}$-hard under polynomial-time Karp reductions unless $\mathsf{NP} = \mathsf{coNP}$.

**Theorem (Aharonov and Regev, 2005).** Let $\mathrm{GapSVP}_{\gamma}$ be the promise problem of deciding, given a basis $B \in \mathbb{Q}^{n \times n}$ of a full-rank lattice $L = \mathcal{L}(B) \subset \mathbb{R}^n$ and a threshold $d > 0$, whether $\lambda_1(L) \le d$ (YES) or $\lambda_1(L) > \gamma \cdot d$ (NO). Let $\mathrm{GapCVP}_{\gamma}$ be the promise problem of deciding, given $(B, t, d)$ with $t \in \mathbb{Q}^n$, whether $\mathrm{dist}(t, L) \le d$ (YES) or $\mathrm{dist}(t, L) > \gamma \cdot d$ (NO). Then for $\gamma(n) = c\sqrt{n}$ (for a universal constant $c > 0$):

$$
\mathrm{GapCVP}_{c\sqrt{n}} \in \mathsf{NP} \cap \mathsf{coNP} \qquad \text{and} \qquad \mathrm{GapSVP}_{c\sqrt{n}} \in \mathsf{NP} \cap \mathsf{coNP}.
$$

## Depends on

- [Approximate lattice problems GapSVP and SIVP](../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/gapsvp-and-sivp.md)
- [The class coNP](../../complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Binary promise reductions for lattice and decoding problems](promise-reductions-for-lattices-and-linear-codes.md)

## Proof depends on

- [Dual lattice](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md)
- [Banaszczyk's shifted Gaussian tail bound](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/banaszczyk-shifted-gaussian-tail.md)

## Expansion

Add planned prerequisite pages for $\mathrm{GapCVP}_\gamma$ and the Goldreich–Micciancio–Safra–Seifert (1999) non-adaptive Karp reduction $\mathrm{GapSVP}_\gamma \le \mathrm{GapCVP}_\gamma$. Prove $\mathrm{GapCVP}_{c\sqrt{n}} \in \mathsf{coNP}$ (membership in $\mathsf{NP}$ is immediate by exhibiting a close lattice vector): define the periodic Gaussian function $f_L(x) = \sum_{v \in L} \exp(-\pi \|x - v\|^2)$ and its dual Fourier expansion via Poisson summation over $L^*$ ([dual lattices](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md)). To certify $\mathrm{dist}(t, L) > \sqrt{n}$ versus $\mathrm{dist}(t, L) < 1/100$ (giving $\mathrm{GapCVP}_{100\sqrt{n}} \in \mathsf{coNP}$, Aharonov and Regev, 2005, Section 1.1 and Section 4), Merlin supplies an $n \times N$ matrix $W$ ($N = \mathrm{poly}(n)$) whose columns $w_1, \dots, w_N$ are sampled from the dual Gaussian distribution, and the verifier performs three checks: (i) $f_W(t) = \frac{1}{N}\sum_{j=1}^N \cos(2\pi \langle w_j, t \rangle) < 1/2$; (ii) every column $w_j$ belongs to the dual lattice $L^*$ (ensuring $f_W$ is $L$-periodic); and (iii) the largest eigenvalue of $W W^\top$ is at most $3N$ (ensuring $f_W(x) \ge 1/2$ for every $x$ within distance $1/100$ of $L$, analyzed via [Banaszczyk Gaussian tail bounds](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/banaszczyk-shifted-gaussian-tail.md)). Finally, apply the GMSS (1999) reduction $\mathrm{GapSVP}_{c\sqrt{n}} \le \mathrm{GapCVP}_{c\sqrt{n}}$ to deduce $\mathrm{GapSVP}_{c\sqrt{n}} \in \mathsf{coNP}$.

## Sources

- D. Aharonov and O. Regev, "Lattice problems in NP ∩ coNP", *Journal of the ACM* 52(5) (2005), 749–765 (conference version: *FOCS 2004*, 362–371).
- O. Goldreich, D. Micciancio, S. Safra, and J.-P. Seifert, "Approximating shortest lattice vectors is not harder than approximating closest lattice vectors", *Information Processing Letters* 71(2) (1999), 55–61.
