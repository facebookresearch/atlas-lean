# Wightman distributions and the reconstruction theorem

A sequence of tempered distributions satisfying Poincaré invariance, the spectral condition, Hermiticity, locality, positive definiteness, and clustering reconstructs a unique Wightman quantum field theory up to unitary equivalence.

For a Hermitian scalar Wightman field $\phi$ on $\mathbb{R}^{1, d-1}$, its $n$-point **Wightman distributions** $W_n \in \mathcal{S}'(\mathbb{R}^{nd})$ ($n \ge 0$, with $W_0 = 1$) are defined via the Schwartz nuclear theorem by

$$
W_n(f_1 \otimes \dots \otimes f_n) = \langle \Omega, \phi(f_1) \cdots \phi(f_n) \Omega \rangle \qquad (f_1, \dots, f_n \in \mathcal{S}(\mathbb{R}^d)).
$$

**Theorem (Wightman reconstruction theorem, 1956).** Suppose $\{W_n \in \mathcal{S}'(\mathbb{R}^{nd})\}_{n \ge 0}$ with $W_0 = 1$ satisfies:

1. **Poincaré invariance:** $W_n$ is invariant under the diagonal action of $\mathcal{P}_+^\uparrow$.
2. **Spectral condition:** For every $n \ge 1$, the reduced distribution $\mathcal{W}_n(\xi_1, \dots, \xi_{n-1}) = W_n(x_1, \dots, x_n)$ in difference variables $\xi_j = x_j - x_{j+1}$ has Fourier transform supported in $\overline{V}_+^{n-1}$.
3. **Hermiticity:** $W_n(x_1, \dots, x_n) = \overline{W_n(x_n, \dots, x_1)}$ as distributions.
4. **Local commutativity:** $W_n(\dots, x_j, x_{j+1}, \dots) = W_n(\dots, x_{j+1}, x_j, \dots)$ wherever $(x_j - x_{j+1})^2 < 0$.
5. **Positive definiteness:** For every terminating sequence $\underline{f} = (f_0, f_1, \dots, f_N)$ with $f_n \in \mathcal{S}(\mathbb{R}^{nd})$,

$$
\sum_{j, k = 0}^N W_{j + k}(f_j^* \otimes f_k) \ge 0,
$$

where $f_j^*(x_1, \dots, x_j) = \overline{f_j(x_j, \dots, x_1)}$.
6. **Cluster property:** For every spacelike vector $a$ ($a^2 < 0$), as $\lambda \to \infty$ in $\mathcal{S}'$,

$$
W_{j+k}(x_1, \dots, x_j, y_1 + \lambda a, \dots, y_k + \lambda a) \to W_j(x_1, \dots, x_j) W_k(y_1, \dots, y_k).
$$

Then there exists a Wightman quantum field theory $(\mathcal{H}, U, \Omega, \mathcal{D}, \phi)$ whose vacuum expectation values are $\{W_n\}$, and it is unique up to unitary equivalence preserving $\Omega$, $U$, and $\phi$ (with an analogous version for multicomponent spinor/tensor fields).

## Depends on

- [Gårding–Wightman axioms for relativistic quantum fields](wightman-axioms-for-quantum-fields.md)

## Proof depends on

- [Gårding–Wightman axioms for relativistic quantum fields](wightman-axioms-for-quantum-fields.md)
- [GNS cyclic vector of a state](../../../Analysis/operator-algebras/representations-and-states/gns-construction/c-star-algebra-gns-cyclic-vector.md)

## Sources

- A. S. Wightman, "Quantum field theory in terms of vacuum expectation values", *Physical Review* 101 (1956), 860–866. https://doi.org/10.1103/PhysRev.101.860, §2 (reconstruction of Hilbert space, fields, and Poincaré representation from $W_n$).
- R. F. Streater and A. S. Wightman, *PCT, Spin and Statistics, and All That*, Princeton Landmarks in Mathematics, Princeton University Press, 2000 (orig. 1964). https://doi.org/10.1515/9781400884230, Chapter 3, §3.4, Theorem 3-7 (Wightman reconstruction theorem).
