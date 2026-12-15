# Uniqueness and spectral gap of the parent Hamiltonian of an injective MPS

For every injective translation-invariant MPS with injectivity length $L \ge 1$, its frustration-free $(L+1)$-local parent Hamiltonian $H_N$ has $|\psi_N\rangle$ as its unique ground state on every periodic chain of length $N \ge 2L$ and admits a uniform spectral gap $\gamma > 0$ independent of $N$.

Let $\{A^{[i]}\}_{i=1}^{d} \subset M_D(\mathbb{C})$ ($d \ge 2$, $D \ge 1$) be an injective translation-invariant MPS tensor with injectivity length $L \ge 1$, and let $H_N = \sum_{k=1}^{N} \tau_k(h)$ be its $(L+1)$-local frustration-free parent Hamiltonian on the periodic chain $(\mathbb{C}^d)^{\otimes N}$.

(Fannes–Nachtergaele–Werner 1992, Theorem 5.4; Nachtergaele 1996, Theorem 3; Perez-Garcia et al. 2007, Theorem 10)

**(1) Intersection property and ground-state uniqueness.** For every open chain of length $M \ge L + 1$, the kernel of the open-boundary parent Hamiltonian $H_M^{\mathrm{open}} = \sum_{k=1}^{M-L} \tau_k(h)$ equals $\mathcal{S}_M = \operatorname{im}(\Gamma_M)$ (of dimension $D^2$ corresponding to the free boundary matrices $X \in M_D(\mathbb{C})$). On a periodic ring of length $N \ge 2L$, closing the boundary enforces the single-trace constraint and yields

$$
\ker(H_N) = \bigcap_{k=1}^{N} \ker(\tau_k(h)) = \mathbb{C}\,|\psi_N\rangle,
$$

so $|\psi_N\rangle$ is the unique ground state of $H_N$.

**(2) Uniform spectral gap.** There exists a strictly positive constant $\gamma_0 > 0$ (depending only on the tensor $A$, independent of $N$) and an integer $N_0 \ge 2L + 1$ such that for all $N \ge N_0$, the spectral gap of $H_N$ satisfies

$$
\gamma(H_N) = \min\bigl(\sigma(H_N) \setminus \{0\}\bigr) \ge \gamma_0 > 0.
$$

## Proof sketch

Part 1 proves the *intersection property* $\mathcal{S}_{m} \otimes \mathbb{C}^d \cap \mathbb{C}^d \otimes \mathcal{S}_{m} = \mathcal{S}_{m+1}$ for all $m \ge L + 1$, where the two blocks overlap on at least $L$ sites, by blocking $L$ consecutive sites so that $\Gamma_L$ has a left inverse $\Gamma_L^{-1}$, forcing matching boundary matrices on the overlapping $L$-site block; closing the ring at $N \ge 2L$ forces $X = c I_D$ in $\Gamma_N(X)$, giving uniqueness. Part 2 applies the martingale method (Nachtergaele 1996, Theorem 3): after blocking into super-sites of length $L$, let $P_{[1, n]}$ project onto $\mathcal{S}_n = \ker(H_n^{\mathrm{open}})$ and define the orthogonal increments $E_n = P_{[1, n-1]} \otimes I - P_{[1, n]}$. Because $\mathbb{E}$ has spectral gap $1 - |\lambda_2| > 0$, the overlap norm $\|P_{[1, n]} (I \otimes P_{[n-\ell, n+1]}) - P_{[1, n+1]}\|$ decays exponentially with $\ell$, dropping below $1/\sqrt{2}$ for fixed finite $\ell$; the martingale inequality then yields a system-size-independent lower bound $\gamma(H_N) \ge \gamma_0 > 0$.

## Depends on

- [Frustration-free parent Hamiltonian of an injective MPS](frustration-free-parent-hamiltonian-of-injective-mps.md)
- [MPS transfer operator and exponential decay of correlations](mps-transfer-operator-and-exponential-correlation-decay.md)

## Proof depends on

- [Injective MPS and the quantum Wielandt inequality](injective-mps-and-quantum-wielandt-bound.md)
- [MPS transfer operator and exponential decay of correlations](mps-transfer-operator-and-exponential-correlation-decay.md)
- [Frustration-free parent Hamiltonian of an injective MPS](frustration-free-parent-hamiltonian-of-injective-mps.md)

## Sources

- M. Fannes, B. Nachtergaele and R. F. Werner, *Finitely correlated states on quantum spin chains*, Commun. Math. Phys. 144 (1992), 443–490, Theorem 5.4. <https://doi.org/10.1007/BF02099178>
- B. Nachtergaele, *The spectral gap for some spin chains with discrete symmetry breaking*, Commun. Math. Phys. 175 (1996), 565–606, Theorem 3. <https://doi.org/10.1007/BF02099509>
- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Theorem 10. <https://doi.org/10.26421/QIC7.5-6-1>
