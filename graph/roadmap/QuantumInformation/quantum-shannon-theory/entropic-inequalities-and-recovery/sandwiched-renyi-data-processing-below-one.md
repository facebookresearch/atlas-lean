# Sandwiched Rényi relative entropy: monotonicity in order and data processing for alpha in [1/2, 1)

For $\alpha \in [1/2, 1)$, the sandwiched Rényi divergence $\widetilde{D}_\alpha(\rho\|\sigma)$ satisfies the data-processing inequality $\widetilde{D}_\alpha(\mathcal{N}(\rho)\|\mathcal{N}(\sigma)) \le \widetilde{D}_\alpha(\rho\|\sigma)$, reduces to $-2\ln F(\rho, \sigma)$ at $\alpha = 1/2$, and is nondecreasing in $\alpha \in [1/2, \infty)$.

Let $\rho$ be a density operator and $\sigma \neq 0$ a positive semidefinite operator on a positive finite-dimensional complex Hilbert space $\mathcal{H}$. For $\alpha \in (0, 1) \cup (1, \infty)$, the *sandwiched Rényi relative entropy* (Müller-Lennert et al. 2013, Definition 2; Wilde–Winter–Yang 2014) is

$$
\widetilde{D}_\alpha(\rho \,\|\, \sigma) = \frac{1}{\alpha - 1} \ln \operatorname{Tr}\!\left[\left(\sigma^{\frac{1-\alpha}{2\alpha}}\, \rho\, \sigma^{\frac{1-\alpha}{2\alpha}}\right)^\alpha\right]
$$

whenever either $\alpha < 1$ and $\rho$ is not orthogonal to $\sigma$ (using the Moore–Penrose pseudoinverse on $\operatorname{supp}(\sigma)$), or $\alpha > 1$ and $\operatorname{supp}(\rho) \subseteq \operatorname{supp}(\sigma)$, and $+\infty$ otherwise.

**(1) Data processing for $\alpha \in [1/2, 1)$.** (Frank–Lieb 2013, Theorem 1) For every quantum channel $\mathcal{N} : \mathcal{L}(\mathcal{H}_A) \to \mathcal{L}(\mathcal{H}_B)$ and every $\alpha \in [1/2, 1)$,

$$
\widetilde{D}_\alpha\bigl(\mathcal{N}(\rho) \,\|\, \mathcal{N}(\sigma)\bigr) \le \widetilde{D}_\alpha(\rho \,\|\, \sigma).
$$

**(2) Fidelity boundary, monotonicity in $\alpha$ and limits.** (Müller-Lennert et al. 2013, Section III.A, Theorem 5 and Theorem 7) At $\alpha = 1/2$, $\widetilde{D}_{1/2}(\rho\|\sigma) = -2\ln F(\rho, \sigma)$ where $F(\rho, \sigma) = \|\sqrt{\rho}\sqrt{\sigma}\|_1$ is root fidelity (so (1) at $\alpha = 1/2$ recovers Uhlmann's monotonicity of fidelity). Moreover, $\alpha \mapsto \widetilde{D}_\alpha(\rho\|\sigma)$ is nondecreasing on $[1/2, \infty)$ (Theorem 7), converging to Umegaki relative entropy $D(\rho\|\sigma)$ as $\alpha \to 1$ and to the max-relative entropy $D_{\max}(\rho\|\sigma) = \ln \inf\{\lambda > 0 : \rho \le \lambda \sigma\}$ as $\alpha \to \infty$ (Theorem 5).

## Expansion

- Prove Ando's convexity theorem in the form used: for a vector $\tilde K$ and $-1 \le p < 0$, the map $Z \mapsto \langle \tilde K, (Z^{p} \otimes Z^{1-p})\tilde K\rangle$ is convex on positive operators $Z$ (used without proof in Frank and Lieb, 2013, arXiv:1306.5358v3, proof of Lemma 5, p. 5, citing T. Ando, *Convexity of certain maps on positive definite matrices and applications to Hadamard products*, Lin. Alg. Appl. 26 (1979), 203–241).
- Prove that for a fixed operator $B$ and $-1 \le p < 0$ the map $A \mapsto \operatorname{Tr}(B^* A^{p} B)^{1/p}$ is concave on positive operators (Frank and Lieb, 2013, arXiv:1306.5358v3, Lemma 5, pp. 3–5).
- Prove that for $0 < \alpha < 1$ and positive operators $\rho, \sigma$, $\operatorname{Tr}(\sigma^{(1-\alpha)/(2\alpha)}\rho\,\sigma^{(1-\alpha)/(2\alpha)})^{\alpha} = \inf_{H \ge 0}\bigl(\alpha \operatorname{Tr} H\rho - (\alpha - 1)\operatorname{Tr}(H^{1/2}\sigma^{(\alpha-1)/\alpha}H^{1/2})^{\alpha/(\alpha-1)}\bigr)$ (stated without proof in Frank and Lieb, 2013, arXiv:1306.5358v3, Lemma 4 and its proof, pp. 3–4).
- Prove that $Q_\alpha(\rho, \sigma) = \operatorname{Tr}(\sigma^{(1-\alpha)/(2\alpha)}\rho\,\sigma^{(1-\alpha)/(2\alpha)})^{\alpha}$ is jointly concave on pairs of non-negative operators for $1/2 \le \alpha < 1$ (Frank and Lieb, 2013, arXiv:1306.5358v3, Proposition 3, pp. 2 and 4).
- Prove that every completely positive trace-preserving map $\mathcal N$ on operators on $\mathbb C^N$ has the form $\mathcal N(\gamma) = \operatorname{Tr}_2 U(\gamma \otimes \tau)U^*$ for some $N' \le N^2$, a density matrix $\tau$ on $\mathbb C^{N'}$ and a unitary $U$ on $\mathbb C^N \otimes \mathbb C^{N'}$ (used without proof in Frank and Lieb, 2013, arXiv:1306.5358v3, proof of Theorem 1, pp. 2–3, citing W. F. Stinespring, *Positive functions on C\*-algebras*, Proc. Amer. Math. Soc. 6 (1955), 211–216).
- Prove that for a channel with Stinespring form $\mathcal N(\gamma) = \operatorname{Tr}_2 U(\gamma \otimes \tau)U^*$ on $\mathbb C^N \otimes \mathbb C^{N'}$, $\mathcal N(\gamma) \otimes (N')^{-1}\mathbf 1 = \int (\mathbf 1 \otimes u)U(\gamma \otimes \tau)U^*(\mathbf 1 \otimes u^*)\,du$ with $du$ the normalized Haar measure on the unitaries of $\mathbb C^{N'}$ (stated without proof in Frank and Lieb, 2013, arXiv:1306.5358v3, proof of Theorem 1, equation (1), p. 3).
- Prove that, for $1/2 \le \alpha < 1$, $Q_\alpha\bigl(\mathcal N(\rho) \otimes (N')^{-1}\mathbf 1, \mathcal N(\sigma) \otimes (N')^{-1}\mathbf 1\bigr) \ge \int Q_\alpha\bigl((\mathbf 1 \otimes u)U(\rho \otimes \tau)U^*(\mathbf 1 \otimes u^*), (\mathbf 1 \otimes u)U(\sigma \otimes \tau)U^*(\mathbf 1 \otimes u^*)\bigr)\,du$ (Frank and Lieb, 2013, arXiv:1306.5358v3, proof of Theorem 1, p. 3).
- Prove that $\widetilde D_\alpha$ is unitarily invariant and satisfies $\widetilde D_\alpha(\rho \otimes \tau \| \sigma \otimes \tau) = \widetilde D_\alpha(\rho \| \sigma)$ for a density matrix $\tau$ (stated without proof in Frank and Lieb, 2013, arXiv:1306.5358v3, proof of Theorem 1, equation (2), p. 3).

Frank and Lieb's proof of data processing for $\alpha \in [1/2, 1)$ depends on Ando's convexity theorem, which does not yet have a Blueprint page. A complete expansion adds pages for:

- **Ando's convexity theorem:** Joint convexity of $(A, B) \mapsto \operatorname{Tr}(K^* A^q K B^r)$ for $q \in [1, 2]$ and $r \in [-1, 0]$ with $q + r \ge 1$ (Ando 1979; Frank–Lieb 2013, p. 2).
- **Order monotonicity $\alpha \mapsto \widetilde{D}_\alpha$:** Prove Theorem 7 of Müller-Lennert et al. (2013) via noncommutative Hölder / Schatten-norm interpolation.

## Depends on

- [Support inclusion and Umegaki relative entropy](../../quantum-states-distances-and-entropy/quantum-relative-entropy/umegaki-relative-entropy.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Proof depends on

- [Data processing for quantum relative entropy under Kraus channels](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-kraus-data-processing.md)
- [Stinespring dilation theorem](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/stinespring-dilation.md)

## Sources

- R. L. Frank and E. H. Lieb, *Monotonicity of a relative Rényi entropy*, J. Math. Phys. 54 (2013), 122201, Theorem 1. <https://doi.org/10.1063/1.4838835>
- M. Müller-Lennert, F. Dupuis, O. Szehr, S. Fehr and M. Tomamichel, *On quantum Rényi entropies: a new generalization and some properties*, J. Math. Phys. 54 (2013), 122203, Definition 2, Section III.A, Theorem 5 and Theorem 7. <https://doi.org/10.1063/1.4838856>
- M. M. Wilde, A. Winter and D. Yang, *Strong converse for the classical capacity of entanglement-breaking and Hadamard channels via a sandwiched Rényi relative entropy*, Commun. Math. Phys. 331 (2014), 593–622, Section 3. <https://doi.org/10.1007/s00220-014-2122-x>
- arXiv:1306.5358v3 (2013), read; published as R. L. Frank and E. H. Lieb, J. Math. Phys. 54 (2013), 122201.
