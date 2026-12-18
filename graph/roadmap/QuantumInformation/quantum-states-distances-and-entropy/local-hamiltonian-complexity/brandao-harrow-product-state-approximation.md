# Brandão–Harrow: product-state approximations to quantum ground states

Brandão and Harrow showed, by an information-theoretic de Finetti argument, that on a $D$-regular interaction graph every state has a product state whose average edge energy is larger by at most $12(d^2 \ln d / D)^{1/3}$, so the dense local Hamiltonian problem with a larger promise gap has classical witnesses.

**Theorem (Brandão–Harrow, 2016).** Let $d \ge 2$ and $D \ge 1$ be integers and let $G = (V, E)$ be a $D$-regular simple graph on $n = |V| \ge 2$ vertices, so $|E| = nD/2 \ge 1$. On $(\mathbb{C}^d)^{\otimes n}$ let

$$
H = \frac{1}{|E|} \sum_{\{u, v\} \in E} H_{uv},
$$

where each $H_{uv}$ is a Hermitian operator acting only on the particles at $u$ and $v$ with operator norm $\|H_{uv}\| \le 1$. Write $e_0(H)$ for the smallest eigenvalue of $H$ and $\ln$ for the natural logarithm.

(a) For every density operator $\rho$ on $(\mathbb{C}^d)^{\otimes n}$ there is a separable state $\sigma$ with $\frac{1}{|E|}\sum_{\{u,v\} \in E} \|\rho_{uv} - \sigma_{uv}\|_1 \le 12 (d^2 \ln d / D)^{1/3}$, where $\rho_{uv}, \sigma_{uv}$ are the two-particle marginals. Consequently there are unit vectors $|\phi_1\rangle, \dots, |\phi_n\rangle \in \mathbb{C}^d$ with

$$
\langle \phi_1 \cdots \phi_n | H | \phi_1 \cdots \phi_n \rangle \le \mathrm{tr}(H \rho) + 12 \Bigl(\frac{d^2 \ln d}{D}\Bigr)^{1/3},
$$

and in particular the minimum energy over product states is at most $e_0(H) + 12 (d^2 \ln d / D)^{1/3}$.

(b) Consider the promise problem: given such $H$ (each $H_{uv}$ a $d^2 \times d^2$ matrix with rational complex entries) and rationals $\alpha < \beta$ and $\delta > 0$ with $\beta - \alpha \ge 12 (d^2 \ln d / D)^{1/3} + \delta$, decide whether $e_0(H) \le \alpha$ or $e_0(H) \ge \beta$. For yes-instances there is a classical witness of length $O(n d \log(n/\delta))$, checked by a verifier running in time $n D d^4 \,\mathrm{poly}\log(1/\delta)$ (in the source's arithmetic convention for the entries), while no witness is accepted on no-instances; so the problem is in $\mathrm{NP}$ when $1/\delta$ is at most exponential in the input length.

## Expansion

The proof conditions on measurement outcomes on a small random subset of particles and uses the chain rule for quantum mutual information: on average over the conditioning, the mutual information between the two endpoints of a random edge is small, of order $\ln d$ divided by the number of conditioned particles, and Pinsker's inequality together with an informationally complete measurement turns small mutual information into closeness of the two-particle marginal to a product. Averaging over edges gives the marginal bound in (a); the energy bound follows from $|\mathrm{tr}(H_{uv} X)| \le \|H_{uv}\| \, \|X\|_1$ and convexity, since some pure product state in the decomposition of $\sigma$ has energy at most $\mathrm{tr}(H\sigma)$. For (b), the witness lists the product state to $O(\log(n/\delta))$ bits per amplitude, and the verifier accepts when its energy is at most $\alpha + 12(d^2 \ln d / D)^{1/3} + \delta/2$; on no-instances every state has energy at least $\beta$, which exceeds this threshold.

Key unstated prerequisites needed before this node is ready for formalization:

- Quantum mutual information, its chain rule and the quantum Pinsker inequality.
- Informationally complete measurements and their distortion bounds for two-particle states.
- Conditioning arguments on random subsets of particles (information-theoretic de Finetti theorems).
- Discretization of product states and the resulting energy error for the NP verifier.

## Depends on

- [The 2-local Hamiltonian problem is QMA-complete](../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/local-hamiltonian-qma-complete.md)
- [Quantum mutual information](../../quantum-shannon-theory/classical-quantum-information/quantum-mutual-information.md)

## Proof depends on

- [Quantum mutual information](../../quantum-shannon-theory/classical-quantum-information/quantum-mutual-information.md)
- [Quantum Pinsker inequality in nats](../quantum-relative-entropy/quantum-pinsker-inequality.md)

## Sources

- F. G. S. L. Brandão and A. W. Harrow, “Product-State Approximations to Quantum States”, *Communications in Mathematical Physics* 342(1) (2016), 47–80, [doi:10.1007/s00220-016-2575-1](https://doi.org/10.1007/s00220-016-2575-1) (Section 2.1.1: Theorem 3 for the marginal bound, Corollary 4 for the product-state energy bound, Corollary 5 for the witness and verifier; numbering of the arXiv version [arXiv:1310.0017](https://arxiv.org/abs/1310.0017)).
