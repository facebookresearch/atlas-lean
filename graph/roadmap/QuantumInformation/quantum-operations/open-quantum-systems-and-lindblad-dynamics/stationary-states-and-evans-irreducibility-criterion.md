# Stationary states, Frigerio uniqueness, and Evans irreducibility

Every finite-dimensional quantum dynamical semigroup admits a stationary state; under a faithful invariant state, uniqueness is equivalent to triviality of the commutant $\{H, L_k, L_k^\dagger\}'$, and by Evans' theorem a semigroup on a von Neumann algebra $\mathcal{M}$ is irreducible if and only if $\mathcal{M} \cap \{H, L_k, L_k^\dagger\}' = \mathbb{C} I$.

Let $\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k=1}^{m} \gamma_k \mathcal{D}[L_k](\rho)$ be a GKSL generator on $M_d(\mathbb{C})$ ($1 \le d < \infty$) with $H = H^\dagger$ and $\gamma_k > 0$.

**(1) Existence of stationary states.** (Rivas–Huelga 2012, Section 5.4, Theorem 5.3; Baumgartner–Narnhofer 2008, Part II, Proposition 1.) The set of density matrices $\mathcal{S}(\mathbb{C}^d) = \{\rho \in M_d(\mathbb{C}) : \rho \ge 0,\, \operatorname{Tr}\rho = 1\}$ contains at least one stationary state $\rho_\infty$ satisfying $\mathcal{L}(\rho_\infty) = 0$ (equivalently $\mathcal{E}_t(\rho_\infty) = \rho_\infty$ for all $t \ge 0$).

**(2) Frigerio's criterion under a faithful invariant state.** (Frigerio 1978; reviewed in Nigro 2019, Section 3.) Suppose the dynamical semigroup admits a *faithful* (maximal-rank, strictly positive) stationary state. Then the stationary state is unique if and only if the commutant of the Hamiltonian and jump operators is trivial:

$$
\{H, L_1, \dots, L_m, L_1^\dagger, \dots, L_m^\dagger\}' = \mathbb{C} I.
$$

**(3) Evans' irreducibility theorem.** (Evans 1977; reviewed in Nigro 2019, Section 3.) Writing the dual generator as $L^*(X) = V(X) + K^\dagger X + X K$ with $V(X) = \sum_{k=1}^{m} \gamma_k L_k^\dagger X L_k$ and $K = iH - \frac{1}{2} V(I)$ on a globally invariant von Neumann algebra $\mathcal{M}$ (for finite dimension, $\mathcal{M} = M_d(\mathbb{C})$), the subalgebra $\mathcal{M}(T) = \{X \in \mathcal{M} : T_t(X^\dagger X) = X^\dagger X,\, T_t(X) = X\ \forall t \ge 0\}$ equals $\mathcal{M} \cap \{L_k, K\}'$. Consequently, the dynamical semigroup $T_t$ is irreducible if and only if

$$
\mathcal{M} \cap \{H, L_1, \dots, L_m, L_1^\dagger, \dots, L_m^\dagger\}' = \mathbb{C} I,
$$

in which case no proper nontrivial subspace is invariant under the semigroup and the stationary state is unique.

## Proof sketch

For (1), take any initial state $\rho(0)$ and form the Cesàro ergodic average $\bar{\rho} = \lim_{T \to \infty} \frac{1}{T}\int_0^T e^{\mathcal{L}\tau}\rho(0)\,d\tau$ (Rivas–Huelga 2012, Section 5.4, Theorem 5.3); since each $e^{\mathcal{L}\tau}$ is a CPTP trace-norm contraction on finite-dimensional $M_d(\mathbb{C})$, $\bar{\rho}$ is a state satisfying $e^{\mathcal{L}\tau}\bar{\rho} = \bar{\rho}$ for all $\tau \ge 0$. For (2) and (3), see the operator-algebraic arguments of Frigerio (1978) and Evans (1977) as reviewed in Nigro (2019, Section 3).

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Heisenberg adjoint Lindbladian and unitality](heisenberg-adjoint-lindbladian-and-unitality.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Heisenberg adjoint Lindbladian and unitality](heisenberg-adjoint-lindbladian-and-unitality.md)

## Sources

- Á. Rivas and S. F. Huelga, *Open Quantum Systems: An Introduction*, Springer, 2012 (`arXiv:1104.5242`), Section 5.4, Theorem 5.3. [https://doi.org/10.1007/978-3-642-23354-8](https://doi.org/10.1007/978-3-642-23354-8), [https://arxiv.org/abs/1104.5242](https://arxiv.org/abs/1104.5242)
- D. Nigro, *On the uniqueness of the steady-state solution of the Lindblad–Gorini–Kossakowski–Sudarshan equation*, J. Stat. Mech. (2019), 043202 (`arXiv:1803.06279`), Section 3. [https://doi.org/10.1088/1742-5468/ab0c1c](https://doi.org/10.1088/1742-5468/ab0c1c), [https://arxiv.org/abs/1803.06279](https://arxiv.org/abs/1803.06279)
- B. Baumgartner and H. Narnhofer, *Analysis of quantum semigroups with GKS–Lindblad generators II. General*, J. Phys. A: Math. Theor. 41 (2008), 395303 (`arXiv:0806.3164`), Proposition 1. [https://doi.org/10.1088/1751-8113/41/39/395303](https://doi.org/10.1088/1751-8113/41/39/395303), [https://arxiv.org/abs/0806.3164](https://arxiv.org/abs/0806.3164)
- D. E. Evans, *Irreducible quantum dynamical semigroups*, Commun. Math. Phys. 54 (1977), 293–297, Theorem 2.1. [https://doi.org/10.1007/BF01614091](https://doi.org/10.1007/BF01614091)
- A. Frigerio, *Stationary states of quantum dynamical semigroups*, Commun. Math. Phys. 63 (1978), 269–276, Theorem 3.1. [https://doi.org/10.1007/BF01196936](https://doi.org/10.1007/BF01196936)
