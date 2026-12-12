# Qudit local Hamiltonians, frustration-freeness and spectral gap

On a finite set $\Lambda$ of $d$-dimensional qudits ($d \ge 2$), a $k$-local Hamiltonian $H = \sum_Z h_Z$ is frustration-free if every ground state simultaneously minimizes each local term $h_Z$ (equivalently $h_Z \Omega = \lambda_{\min}(h_Z)\, \Omega$; after shifting each term so that $\lambda_{\min}(h_Z) = 0$, this reads $h_Z \Omega = 0$), and has spectral gap $\gamma = E_1 - E_0 > 0$ when its ground-state energy $E_0$ is strictly separated from the rest of $\sigma(H)$.

Let $\Lambda$ be a finite vertex set ($|\Lambda| \ge 1$) with local Hilbert space $\mathcal{H}_x = \mathbb{C}^d$ ($d \ge 2$) at each site $x \in \Lambda$ and total space $\mathcal{H}_\Lambda = \bigotimes_{x \in \Lambda} \mathcal{H}_x$.

**(1) $k$-local qudit Hamiltonian and spectral gap.** A Hermitian operator $H = \sum_{Z \in \mathcal{F}} h_Z$ on $\mathcal{H}_\Lambda$ is a *$k$-local Hamiltonian* ($k \ge 1$) if each $h_Z$ is Hermitian and acts nontrivially only on a subset $Z \subseteq \Lambda$ of size $|Z| \le k$ (tensored with $I_{\Lambda \setminus Z}$). Writing $E_0 = \min \sigma(H)$ for the ground-state energy and $\mathcal{G} = \ker(H - E_0 I)$ for the ground-state subspace, the *spectral gap* above $\mathcal{G}$ is

$$
\gamma(H) = \min\Bigl(\sigma(H) \setminus \{E_0\}\Bigr) - E_0 > 0
$$

whenever $H$ is not a scalar multiple of the identity; $H$ has a *unique gapped ground state* if $\dim \mathcal{G} = 1$ and $\gamma(H) > 0$.

**(2) Frustration-freeness and projector form.** Call $H = \sum_Z h_Z$ *frustration-free* if $\mathcal{G} = \bigcap_Z \ker(h_Z - \lambda_{\min}(h_Z) I)$, meaning every ground state of $H$ simultaneously minimizes every local term $h_Z$. Shifting each $h_Z$ by $-\lambda_{\min}(h_Z) I$ gives $h_Z \ge 0$ and $E_0 = 0$; replacing each positive semidefinite term $h_Z$ by the orthogonal projector $Q_Z$ onto $\operatorname{ran}(h_Z)$ yields a *frustration-free projector Hamiltonian* $H_Q = \sum_Z Q_Z$ with the exact same ground-state subspace $\mathcal{G} = \bigcap_Z \ker(Q_Z)$ and, when the maximum shifted norm $\max_Z \|h_Z\|$ is nonzero, spectral gap $\gamma(H_Q) \ge \gamma(H) / \max_Z \|h_Z\|$.

## Depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Sources

- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Section 3. <https://doi.org/10.26421/QIC7.5-6-1>
- I. Arad, Z. Landau and U. Vazirani, *Improved one-dimensional area law for frustration-free systems*, Phys. Rev. B 85 (2012), 195145, Section II.A. <https://doi.org/10.1103/PhysRevB.85.195145>
