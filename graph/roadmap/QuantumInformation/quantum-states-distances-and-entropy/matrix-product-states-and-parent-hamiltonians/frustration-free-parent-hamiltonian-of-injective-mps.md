# Frustration-free parent Hamiltonian of an injective MPS

For an injective translation-invariant MPS of injectivity length $L \ge 1$, projecting out the orthogonal complement of the $(L+1)$-site MPS subspace $\mathcal{S}_{L+1} = \operatorname{im}(\Gamma_{L+1})$ defines a translation-invariant frustration-free $(L+1)$-local parent Hamiltonian $H_N = \sum_k \tau_k(h)$ annihilating $|\psi_N\rangle$.

Let $\{A^{[i]}\}_{i=1}^{d} \subset M_D(\mathbb{C})$ ($d \ge 2$, $D \ge 1$) be an injective translation-invariant MPS tensor with injectivity length $L \ge 1$ (so $\Gamma_L : M_D(\mathbb{C}) \to (\mathbb{C}^d)^{\otimes L}$ is injective, hence $\dim \operatorname{im}(\Gamma_L) = D^2$). Consider a block of $L + 1$ contiguous sites (which requires $d^{L+1} > D^2$, automatically true whenever $L$ is chosen large enough; in particular, $\dim \operatorname{im}(\Gamma_{L+1}) = D^2 < d^{L+1}$ as soon as $d \ge 2$ and $\Gamma_L$ is injective, since $D^2 = \dim \operatorname{im}(\Gamma_L) \le d^L < d^{L+1}$).

Define the local *MPS subspace* on $L + 1$ sites by

$$
\mathcal{S}_{L+1} = \operatorname{im}(\Gamma_{L+1}) = \left\{ \sum_{i_1, \dots, i_{L+1} = 1}^{d} \operatorname{Tr}\bigl(X\, A^{[i_1]} \cdots A^{[i_{L+1}]}\bigr)\, |i_1 \cdots i_{L+1}\rangle : X \in M_D(\mathbb{C}) \right\} \subseteq (\mathbb{C}^d)^{\otimes (L+1)},
$$

and let $h \in \mathcal{L}\bigl((\mathbb{C}^d)^{\otimes(L+1)}\bigr)$ be the orthogonal projector onto $\mathcal{S}_{L+1}^\perp$. For any periodic chain of length $N \ge L + 1$, the *parent Hamiltonian* of the MPS is

$$
H_N = \sum_{k=1}^{N} \tau_k(h),
$$

where $\tau_k(h)$ acts as $h$ on sites $\{k, k+1, \dots, k+L\} \pmod N$ and as the identity elsewhere. Every reduced density operator of $|\psi_N\rangle$ on $L+1$ contiguous sites is supported inside $\mathcal{S}_{L+1}$, so $\tau_k(h)|\psi_N\rangle = 0$ for every $k$ and $H_N \ge 0$ is frustration-free with $|\psi_N\rangle \in \ker(H_N)$.

## Depends on

- [Injective MPS and the quantum Wielandt inequality](injective-mps-and-quantum-wielandt-bound.md)
- [Qudit local Hamiltonians, frustration-freeness and spectral gap](../lieb-robinson-bounds-and-area-laws/qudit-frustration-free-hamiltonian-and-spectral-gap.md)

## Proof depends on

- [Injective MPS and the quantum Wielandt inequality](injective-mps-and-quantum-wielandt-bound.md)

## Sources

- M. Fannes, B. Nachtergaele and R. F. Werner, *Finitely correlated states on quantum spin chains*, Commun. Math. Phys. 144 (1992), 443–490, Section 5. <https://doi.org/10.1007/BF02099178>
- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Section 3.3. <https://doi.org/10.26421/QIC7.5-6-1>
