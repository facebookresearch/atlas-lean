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

Frank and Lieb's proof of data processing for $\alpha \in [1/2, 1)$ depends on Ando's convexity theorem, which does not yet have a Blueprint page. A complete expansion adds pages for:

- **Ando's convexity theorem:** Joint convexity of $(A, B) \mapsto \operatorname{Tr}(K^* A^q K B^r)$ for $q \in [1, 2]$ and $r \in [-1, 0]$ with $q + r \ge 1$ (Ando 1979; Frank–Lieb 2013, p. 2).
- **Variational concavity of $Q_\alpha(\rho, \sigma)$ for $\alpha \in [1/2, 1)$:** Express $Q_\alpha(\rho, \sigma) = \operatorname{Tr}((\sigma^{(1-\alpha)/(2\alpha)}\rho\sigma^{(1-\alpha)/(2\alpha)})^\alpha)$ via optimization over positive operators $H > 0$ and apply Ando's theorem to establish joint concavity of $Q_\alpha$, yielding data processing via Stinespring dilation and partial trace.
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
