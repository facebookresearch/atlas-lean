# Decoherence-free subspace algebraic criterion

A subspace $\mathcal{H}_{\mathrm{DFS}} \subseteq \mathbb{C}^d$ is decoherence-free under a GKSL generator $\mathcal{L}(\rho) = -i[H, \rho] + \sum_k \gamma_k \mathcal{D}[L_k](\rho)$ ($\gamma_k > 0$) if and only if each $L_k$ acts as a scalar $c_k I$ on $\mathcal{H}_{\mathrm{DFS}}$ and $H_{\mathrm{ev}} = H + \frac{i}{2}\sum_k \gamma_k (c_k^* L_k - c_k L_k^\dagger)$ leaves $\mathcal{H}_{\mathrm{DFS}}$ invariant.

Let $\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k=1}^{m} \gamma_k \mathcal{D}[L_k](\rho)$ be a GKSL generator on $M_d(\mathbb{C})$ ($1 \le d < \infty$) with $H = H^\dagger$ and $\gamma_k > 0$. Let $\mathcal{H}_{\mathrm{DFS}} \subseteq \mathbb{C}^d$ be a nonzero subspace with orthogonal projector $P$. Call $\mathcal{H}_{\mathrm{DFS}}$ a *decoherence-free subspace* (DFS) if for every density operator $\rho_0$ supported on $\mathcal{H}_{\mathrm{DFS}}$ ($\rho_0 = P \rho_0 P$), the trajectory $\rho(t) = e^{t\mathcal{L}}(\rho_0)$ remains supported on $\mathcal{H}_{\mathrm{DFS}}$ and evolves unitarily: there exists a Hermitian operator $H_{\mathrm{DFS}}$ on $\mathcal{H}_{\mathrm{DFS}}$ such that $\mathcal{E}_t(\rho_0) = e^{-i t H_{\mathrm{DFS}}} \rho_0 e^{i t H_{\mathrm{DFS}}}$ for all $t \ge 0$.

**(Theorem, Karasik–Marzlin–Sanders–Whaley 2008, Section IV, Theorem 6, eqs. (4.4)–(4.5), refining Lidar–Chuang–Whaley 1998.)** The subspace $\mathcal{H}_{\mathrm{DFS}}$ is a decoherence-free subspace for $\mathcal{L}$ if and only if:

**(1) Common degenerate eigenvector condition.** For every $k \in \{1, \dots, m\}$, there exists a scalar $c_k \in \mathbb{C}$ such that

$$
L_k |\psi\rangle = c_k |\psi\rangle \qquad \text{for all } |\psi\rangle \in \mathcal{H}_{\mathrm{DFS}}
$$

(equivalently $L_k P = c_k P$); and

**(2) Effective-Hamiltonian invariance.** The Hermitian operator

$$
H_{\mathrm{ev}} = H + \frac{i}{2}\sum_{k=1}^{m} \gamma_k \bigl(c_k^* L_k - c_k L_k^\dagger\bigr)
$$

leaves $\mathcal{H}_{\mathrm{DFS}}$ invariant: $[H_{\mathrm{ev}}, P] = 0$. When (1) and (2) hold, the generator acts on every $\rho = P \rho P$ purely unitarily as $\mathcal{L}(\rho) = -i[P H_{\mathrm{ev}} P, \rho]$.

## Proof sketch

If (1) and (2) hold and $\rho = P \rho P$, then $L_k \rho = c_k \rho$ and $\rho L_k^\dagger = c_k^* \rho$, so

$$
\mathcal{D}[L_k](\rho) = |c_k|^2 \rho - \frac{1}{2}(c_k L_k^\dagger \rho + c_k^* \rho L_k) = \frac{1}{2}\bigl((c_k^* L_k - c_k L_k^\dagger)\rho - \rho(c_k^* L_k - c_k L_k^\dagger)\bigr).
$$

Summing with $\gamma_k$ and combining with $-i[H, \rho]$ gives $\mathcal{L}(\rho) = -i[H_{\mathrm{ev}}, \rho]$. Because $[H_{\mathrm{ev}}, P] = 0$, this equals $-i[P H_{\mathrm{ev}} P, \rho]$, which generates unitary evolution inside $\mathcal{H}_{\mathrm{DFS}}$.

Conversely, if $\mathcal{H}_{\mathrm{DFS}}$ is decoherence-free, then for every unit vector $|\psi\rangle \in \mathcal{H}_{\mathrm{DFS}}$ the purity $\operatorname{Tr}(\rho(t)^2)$ has zero derivative at $t = 0$ for $\rho_0 = |\psi\rangle\langle\psi|$. Direct computation yields

$$
\left.\frac{d}{dt}\operatorname{Tr}(\rho(t)^2)\right|_{t=0} = 2\operatorname{Tr}\bigl(\rho_0 \mathcal{L}(\rho_0)\bigr) = -2 \sum_{k=1}^{m} \gamma_k \bigl(\|L_k|\psi\rangle\|^2 - |\langle\psi|L_k|\psi\rangle|^2\bigr) = 0.
$$

Since $\gamma_k > 0$ and $\|L_k|\psi\rangle\|^2 \ge |\langle\psi|L_k|\psi\rangle|^2$ by Cauchy–Schwarz with equality iff $L_k|\psi\rangle \in \mathbb{C}|\psi\rangle$, every $|\psi\rangle \in \mathcal{H}_{\mathrm{DFS}}$ is an eigenvector of $L_k$. A linear operator for which every nonzero vector in a subspace is an eigenvector acts as a scalar $c_k I$ on that subspace, establishing (1). Substituting (1) into $\mathcal{L}(\rho) = -i[H_{\mathrm{ev}}, \rho]$ and requiring $\operatorname{ran}(\mathcal{L}(P\rho P)) \subseteq \mathcal{H}_{\mathrm{DFS}}$ for all $\rho$ yields $[H_{\mathrm{ev}}, P] = 0$.

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)

## Sources

- R. I. Karasik, K.-P. Marzlin, B. C. Sanders and K. B. Whaley, *Criteria for dynamically stable decoherence-free subspaces and incoherently generated coherences*, Phys. Rev. A 77 (2008), 052301 (`arXiv:quant-ph/0702243v3`), Section IV, Theorem 6, eqs. (4.4)–(4.5). [https://doi.org/10.1103/PhysRevA.77.052301](https://doi.org/10.1103/PhysRevA.77.052301), [https://arxiv.org/abs/quant-ph/0702243v3](https://arxiv.org/abs/quant-ph/0702243v3)
- D. A. Lidar, I. L. Chuang and K. B. Whaley, *Decoherence-Free Subspaces for Quantum Computation*, Phys. Rev. Lett. 81 (1998), 2594–2597. [https://doi.org/10.1103/PhysRevLett.81.2594](https://doi.org/10.1103/PhysRevLett.81.2594)
